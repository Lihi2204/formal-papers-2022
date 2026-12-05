module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Crescenzo, Barbara Martinucci,
   Serena Spina, "Continuous-time multi-type Ehrenfest model and related Ornstein-Uhlenbeck
   diffusion on a star graph", arXiv:2201.03977v1, https://arxiv.org/abs/2201.03977, DOI:
   https://doi.org/10.1002/mma.8123. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.OrnsteinUhlenbeck
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2201_03977.Lumpability

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Basic

/-!
# Ornstein--Uhlenbeck Diffusion Approximation on a Star Graph (`arXiv:2201.03977v1`, Section 5.0)

This module formalizes the scaling parameterization and the Ornstein--Uhlenbeck diffusion
approximation on a $d$-ray star graph $\{0\} \cup ((0, \infty) \times \mathrm{Fin}\, d)$: rate
scaling, Fokker--Planck forward operator and backward generator identification, the spider PDE
specification `IsSpiderDiffusionDensity` and rigorous Taylor scaling limits, origin current
conservation, the cumulative reflected Ornstein--Uhlenbeck PDE, and an explicit time-dependent
Gaussian transition density witness when $\beta = 0$.

## Main declarations

* `Papers.arxiv_2201_03977.scaledArrivalRate`, `Papers.arxiv_2201_03977.scaledDepartureRate`,
  `Papers.arxiv_2201_03977.spiderSigmaSq`, `Papers.arxiv_2201_03977.spiderBeta`,
  `Papers.arxiv_2201_03977.spiderDrift`, `Papers.arxiv_2201_03977.spiderInfVar`,
  `Papers.arxiv_2201_03977.spiderFokkerPlanckOp`, `Papers.arxiv_2201_03977.spiderBackwardOp`:
  scaling parameterization, forward Fokker--Planck operator, and backward generator.
* `Papers.arxiv_2201_03977.IsSpiderDiffusionDensity`,
  `Papers.arxiv_2201_03977.discreteInteriorOp`,
  `Papers.arxiv_2201_03977.tendsto_discreteInteriorOp_spiderFokkerPlanckOp`,
  `Papers.arxiv_2201_03977.tendsto_discreteOriginReflection`,
  `Papers.arxiv_2201_03977.tendsto_discreteOriginSwitching`,
  `Papers.arxiv_2201_03977.tendsto_discreteTopBoundary`,
  `Papers.arxiv_2201_03977.originSwitching_iff_currentBalance`:
  spider Fokker--Planck boundary-value problem, scaling limits, and origin current balance.
* `Papers.arxiv_2201_03977.cumulativeSpiderDensity`,
  `Papers.arxiv_2201_03977.hasDerivAt_cumulativeSpiderDensity`,
  `Papers.arxiv_2201_03977.cumulativeSpiderDensity_origin_reflection`,
  `Papers.arxiv_2201_03977.tendsto_cumulativeSpiderDensity_atTop`,
  `Papers.arxiv_2201_03977.reflectedZeroDriftSpiderKernel`,
  `Papers.arxiv_2201_03977.isSpiderDiffusionDensity_reflectedZeroDriftSpiderKernel`,
  `Papers.arxiv_2201_03977.integral_cumulativeSpiderDensity_reflectedZeroDriftSpiderKernel`:
  cumulative reflected Ornstein--Uhlenbeck PDE and time-dependent $\beta = 0$ transition witness.

## Source correspondence

Corresponds to `paper_arxiv.tex` (`arXiv:2201.03977v1`), Section 5
(, lines 1329–1602):

* , , :
  `scaledArrivalRate`, `scaledDepartureRate`, `scaledArrivalRate_pos_and_scaledDepartureRate_pos`,
  `scaledArrivalRate_add_scaledDepartureRate`, `scaledArrivalRate_sub_scaledDepartureRate`,
  `spiderSigmaSq`, `spiderBeta`, `spiderDrift`, `spiderInfVar`.
* , , , ,
  , , ,
  , ,
  :
  `spiderFokkerPlanckOp`, `spiderFokkerPlanckOp_eq_expanded`, `IsSpiderDiffusionDensity`,
  `discreteInteriorOp`, `tendsto_discreteInteriorOp_spiderFokkerPlanckOp`,
  `tendsto_discreteOriginReflection`, `tendsto_discreteOriginSwitching`,
  `tendsto_discreteTopBoundary`.
*  (Remark 5.1): `originSwitching_iff_currentBalance`.
* , ,  (Proposition 5.2)
  and zero-drift transition kernel (lines 1599–1601):
  `cumulativeSpiderDensity`, `hasDerivAt_cumulativeSpiderDensity`,
  `cumulativeSpiderDensity_origin_reflection`, `tendsto_cumulativeSpiderDensity_atTop`,
  `reflectedZeroDriftSpiderKernel`, `isSpiderDiffusionDensity_reflectedZeroDriftSpiderKernel`,
  `integral_cumulativeSpiderDensity_reflectedZeroDriftSpiderKernel`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2201_03977

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-! ### 1. Scaling parameterization and Ornstein--Uhlenbeck operators -/

section ScalingParameters

/-- Scaled particle arrival rate $\lambda = \alpha / 2 + (\gamma / 2) \epsilon$. -/
def scaledArrivalRate (α γ ε : ℝ) : ℝ := α / 2 + γ / 2 * ε

/-- Definitional expansion of `scaledArrivalRate`. -/
theorem scaledArrivalRate_def (α γ ε : ℝ) : scaledArrivalRate α γ ε = α / 2 + γ / 2 * ε := by rfl

/-- Scaled particle departure rate $\mu = \alpha / 2 - (\gamma / 2) \epsilon$. -/
def scaledDepartureRate (α γ ε : ℝ) : ℝ := α / 2 - γ / 2 * ε

/-- Definitional expansion of `scaledDepartureRate`. -/
theorem scaledDepartureRate_def (α γ ε : ℝ) :
    scaledDepartureRate α γ ε = α / 2 - γ / 2 * ε := by rfl

/-- Both scaled rates are strictly positive when $\epsilon > 0$ and $|\gamma| < \alpha / \epsilon$
(which in particular entails $\alpha > 0$). -/
theorem scaledArrivalRate_pos_and_scaledDepartureRate_pos {α γ ε : ℝ}
    (hε : 0 < ε) (hγ : |γ| < α / ε) :
    0 < scaledArrivalRate α γ ε ∧ 0 < scaledDepartureRate α γ ε := by
  rw [abs_lt] at hγ
  have h1 : -α < γ * ε := by linarith [(lt_div_iff₀ hε).mp (neg_lt.mp hγ.1)]
  have h2 : γ * ε < α := (lt_div_iff₀ hε).mp hγ.2
  rw [scaledArrivalRate_def, scaledDepartureRate_def]; exact ⟨by linarith, by linarith⟩

/-- Sum identity $\lambda + \mu = \alpha$ for the scaled rates. -/
@[simp, grind =]
theorem scaledArrivalRate_add_scaledDepartureRate (α γ ε : ℝ) :
    scaledArrivalRate α γ ε + scaledDepartureRate α γ ε = α := by
  rw [scaledArrivalRate_def, scaledDepartureRate_def]; ring

/-- Difference identity $\lambda - \mu = \gamma \epsilon$ for the scaled rates. -/
@[simp, grind =]
theorem scaledArrivalRate_sub_scaledDepartureRate (α γ ε : ℝ) :
    scaledArrivalRate α γ ε - scaledDepartureRate α γ ε = γ * ε := by
  rw [scaledArrivalRate_def, scaledDepartureRate_def]; ring

/-- Limiting infinitesimal variance parameter $\sigma^2 = \alpha \nu$. -/
def spiderSigmaSq (α ν : ℝ) : ℝ := α * ν

/-- Definitional expansion of `spiderSigmaSq`. -/
theorem spiderSigmaSq_def (α ν : ℝ) : spiderSigmaSq α ν = α * ν := by rfl

/-- Positivity $\sigma^2 = \alpha \nu > 0$ for $\alpha > 0$ and $\nu > 0$. -/
theorem spiderSigmaSq_pos {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) : 0 < spiderSigmaSq α ν :=
  mul_pos hα hν

/-- Limiting equilibrium drift center $\beta = \gamma \nu / \alpha$. -/
def spiderBeta (α γ ν : ℝ) : ℝ := γ * ν / α

/-- Definitional expansion of `spiderBeta`. -/
theorem spiderBeta_def (α γ ν : ℝ) : spiderBeta α γ ν = γ * ν / α := by rfl

/-- Product identity $\alpha \beta = \gamma \nu$ when $\alpha \ne 0$. -/
theorem mul_spiderBeta {α γ ν : ℝ} (hα : α ≠ 0) : α * spiderBeta α γ ν = γ * ν := by
  rw [spiderBeta_def]; field_simp

/-- Linear restoring drift $A_1(x) = -\alpha (x - \beta)$ along each ray of the star graph. -/
def spiderDrift (α β x : ℝ) : ℝ := -α * (x - β)

/-- Definitional expansion of `spiderDrift`. -/
theorem spiderDrift_def (α β x : ℝ) : spiderDrift α β x = -α * (x - β) := by rfl

/-- Constant infinitesimal variance $A_2(\sigma) = \sigma^2$ along each ray of the star graph. -/
def spiderInfVar (σ : ℝ) : ℝ := σ ^ 2

/-- Definitional expansion of `spiderInfVar`. -/
theorem spiderInfVar_def (σ : ℝ) : spiderInfVar σ = σ ^ 2 := by rfl

/-- Forward Fokker--Planck spatial differential operator
$\mathcal{L}^* g(x) = -\frac{d}{dx}[(-\alpha(x - \beta)) g(x)] + \frac{1}{2}\sigma^2 g''(x)$
associated with the Ornstein--Uhlenbeck process along a ray. -/
def spiderFokkerPlanckOp (α β σ : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ spiderDrift α β y * g y) x + (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv g) x

/-- Definitional expansion of `spiderFokkerPlanckOp`. -/
theorem spiderFokkerPlanckOp_def (α β σ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    spiderFokkerPlanckOp α β σ g x =
      -deriv (fun y ↦ spiderDrift α β y * g y) x + (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv g) x := by
  rfl

/-- Expanded form $\mathcal{L}^* g(x) = \alpha g(x) + \alpha (x - \beta) g'(x)
  + \frac{1}{2}\sigma^2 g''(x)$ for any function $g$ differentiable at $x$. -/
theorem spiderFokkerPlanckOp_eq_expanded (α β σ : ℝ) {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) :
    spiderFokkerPlanckOp α β σ g x =
      α * g x + α * (x - β) * deriv g x + (1 / 2 : ℝ) * σ ^ 2 * deriv (deriv g) x := by
  rw [spiderFokkerPlanckOp_def]
  have hd : HasDerivAt (fun y ↦ spiderDrift α β y) (-α) x := by
    simpa [spiderDrift_def] using ((hasDerivAt_id x).sub_const β).const_mul (-α)
  have hprod : HasDerivAt (fun y ↦ spiderDrift α β y * g y)
      (-α * g x + spiderDrift α β x * deriv g x) x := hd.mul hg.hasDerivAt
  rw [hprod.deriv, spiderDrift_def]; ring

/-- Backward Kolmogorov spatial differential operator
$\mathcal{L} \varphi(x) = -\alpha(x - \beta) \varphi'(x) + \frac{1}{2}\sigma^2 \varphi''(x)$,
the formal $L^2$-adjoint of `spiderFokkerPlanckOp`. -/
def spiderBackwardOp (α β σ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  spiderDrift α β x * deriv φ x + (1 / 2 : ℝ) * spiderInfVar σ * deriv (deriv φ) x

/-- Definitional expansion of `spiderBackwardOp`. -/
theorem spiderBackwardOp_def (α β σ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    spiderBackwardOp α β σ φ x =
      spiderDrift α β x * deriv φ x + (1 / 2 : ℝ) * spiderInfVar σ * deriv (deriv φ) x := by rfl

/-- Exact agreement of `spiderBackwardOp` with the canonical Ornstein--Uhlenbeck generator
`ProbabilityTheory.ornsteinUhlenbeckGenerator`. -/
@[simp, grind =]
theorem spiderBackwardOp_eq_ornsteinUhlenbeckGenerator (α β σ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    spiderBackwardOp α β σ φ x = ProbabilityTheory.ornsteinUhlenbeckGenerator α β σ φ x := by
  rw [spiderBackwardOp_def, spiderDrift_def, spiderInfVar_def,
    ProbabilityTheory.ornsteinUhlenbeckGenerator_apply]

end ScalingParameters

/-! ### 2. Spider Fokker--Planck boundary-value specification and rigorous scaling limits -/

section SpiderDiffusionPDE

/-- Predicate asserting that $f : \mathbb{R} \to \mathrm{Fin}\, d \to \mathbb{R} \to \mathbb{R}$
satisfies the Ornstein--Uhlenbeck Fokker--Planck PDE on each open ray $(0, \infty)$ together with
the origin total-flux reflection condition, the origin Markov ray-switching relation determined by
$C$, and vanishing at $+\infty$ for all $t > 0$. -/
structure IsSpiderDiffusionDensity (d : ℕ) (α β σ : ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (f : ℝ → Fin d → ℝ → ℝ) : Prop where
  /-- Interior spatial $C^2$-differentiability and Fokker--Planck time evolution for $x > 0$,
  $t > 0$. -/
  interior_pde : ∀ ⦃x : ℝ⦄, 0 < x → ∀ ⦃t : ℝ⦄, 0 < t → ∀ j : Fin d,
    DifferentiableAt ℝ (fun y ↦ f y j t) x ∧
      DifferentiableAt ℝ (deriv (fun y ↦ f y j t)) x ∧
      HasDerivAt (fun s ↦ f x j s) (spiderFokkerPlanckOp α β σ (fun y ↦ f y j t) x) t
  /-- Right-hand spatial differentiability at the origin $x = 0$ for $t > 0$. -/
  origin_diffWithin : ∀ ⦃t : ℝ⦄, 0 < t → ∀ j : Fin d,
    DifferentiableWithinAt ℝ (fun y ↦ f y j t) (Ici 0) 0
  /-- Total probability-flux reflection condition at the vertex $x = 0$ summed over all rays. -/
  origin_reflection : ∀ ⦃t : ℝ⦄, 0 < t →
    ∑ l : Fin d, (α * β * f 0 l t - (σ ^ 2 / 2) * derivWithin (fun y ↦ f y l t) (Ici 0) 0) = 0
  /-- Ray-switching boundary relation $f(0, j, t) = \sum_{l} C_{l, j} f(0, l, t)$ at $x = 0$. -/
  origin_switching : ∀ ⦃t : ℝ⦄, 0 < t → ∀ j : Fin d,
    f 0 j t = ∑ l : Fin d, C l j * f 0 l t
  /-- Spatial decay $\lim_{x \to +\infty} f(x, j, t) = 0$ along every ray. -/
  tendsto_atTop : ∀ ⦃t : ℝ⦄, 0 < t → ∀ j : Fin d,
    Tendsto (fun x ↦ f x j t) atTop (𝓝 0)

/-- When a function $g : \mathbb{R} \to \mathbb{R}$ is differentiable at $0$, its right-hand
derivative `derivWithin g (Ici 0) 0` agrees with `deriv g 0`. -/
theorem derivWithin_Ici_zero_eq_deriv {g : ℝ → ℝ} (hg : DifferentiableAt ℝ g 0) :
    derivWithin g (Ici 0) 0 = deriv g 0 :=
  hg.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Rescaled discrete spatial difference operator from the interior Kolmogorov forward equation at
spatial coordinate $x = k \epsilon$ with scaled capacity $N_\epsilon = N \epsilon$. -/
def discreteInteriorOp (N_eps α γ ε : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  scaledDepartureRate α γ ε * ((N_eps + x + ε) / ε) * g (x + ε) +
    scaledArrivalRate α γ ε * ((N_eps - x + ε) / ε) * g (x - ε) -
    ((scaledArrivalRate α γ ε + scaledDepartureRate α γ ε) * N_eps -
      (scaledArrivalRate α γ ε - scaledDepartureRate α γ ε) * x) / ε * g x

/-- Definitional expansion of `discreteInteriorOp`. -/
theorem discreteInteriorOp_def (N_eps α γ ε : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    discreteInteriorOp N_eps α γ ε g x =
      scaledDepartureRate α γ ε * ((N_eps + x + ε) / ε) * g (x + ε) +
        scaledArrivalRate α γ ε * ((N_eps - x + ε) / ε) * g (x - ε) -
        ((scaledArrivalRate α γ ε + scaledDepartureRate α γ ε) * N_eps -
          (scaledArrivalRate α γ ε - scaledDepartureRate α γ ε) * x) / ε * g x := by rfl

/-- Second-order Peano Taylor remainder: for a $C^2$ function $g : \mathbb{R} \to \mathbb{R}$,
$(g(x + h) - g(x) - g'(x) h - \frac{1}{2} g''(x) h^2) / h^2 \to 0$ as $h \to 0$. -/
private lemma tendsto_taylor_two_peano {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    Tendsto (fun h : ℝ ↦
      (g (x + h) - (g x + deriv g x * h + (1 / 2 : ℝ) * deriv (deriv g) x * h ^ 2)) / h ^ 2)
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ, hbound⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le
    (a := x - 1) (b := x + 1) (fun z _ ↦ hg.contDiffAt) (half_pos hη)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min δ 1, lt_min hδ one_pos, fun h hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh ⊢
  by_cases hh0 : h = 0
  · subst hh0; simp [hη]
  · have hh1 : |h| < 1 := lt_of_lt_of_le hh (min_le_right δ 1)
    have hhδ : |h| < δ := lt_of_lt_of_le hh (min_le_left δ 1)
    have hb := hbound x ⟨by linarith, by linarith⟩ (x + h)
      ⟨by linarith [(abs_lt.mp hh1).1], by linarith [(abs_lt.mp hh1).2]⟩ (by simpa using hhδ)
    rw [TauCeti.taylorWithinEval_univ_two, show (x + h) - x = h by ring] at hb
    have hsq_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh0
    rw [abs_div, abs_of_pos hsq_pos]
    calc |g (x + h) - (g x + deriv g x * h + 1 / 2 * deriv (deriv g) x * h ^ 2)| / h ^ 2
        ≤ (η / 2 * h ^ 2) / h ^ 2 := div_le_div_of_nonneg_right hb hsq_pos.le
      _ = η / 2 := mul_div_cancel_right₀ (η / 2) hsq_pos.ne'
      _ < η := half_lt_self hη

/-- Interior scaling limit: for any $C^2$ spatial profile $g : \mathbb{R} \to \mathbb{R}$ and any
scaling sequences $N_n \in \mathbb{N}$ and $\epsilon_n \to 0^+$ with $N_n \epsilon_n^2 \to \nu > 0$
and $\alpha > 0$, `discreteInteriorOp (N_n * ε_n) α γ ε_n g x` converges to
`spiderFokkerPlanckOp α (spiderBeta α γ ν) (√(spiderSigmaSq α ν)) g x`. -/
theorem tendsto_discreteInteriorOp_spiderFokkerPlanckOp {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    {N : ℕ → ℕ} {ε : ℕ → ℝ} {α γ ν : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hν_lim : Tendsto (fun n ↦ (N n : ℝ) * ε n ^ 2) atTop (𝓝 ν)) (x : ℝ) :
    Tendsto (fun n ↦ discreteInteriorOp ((N n : ℝ) * ε n) α γ (ε n) g x) atTop
      (𝓝 (spiderFokkerPlanckOp α (spiderBeta α γ ν)
        (Real.sqrt (spiderSigmaSq α ν)) g x)) := by
  let Rplus : ℝ → ℝ := fun h ↦
    (g (x + h) - (g x + deriv g x * h + (1 / 2 : ℝ) * deriv (deriv g) x * h ^ 2)) / h ^ 2
  let Rminus : ℝ → ℝ := fun h ↦ Rplus (-h)
  have hRp : Tendsto (fun n ↦ Rplus (ε n)) atTop (𝓝 0) :=
    (tendsto_taylor_two_peano hg x).comp hε_lim
  have hRm : Tendsto (fun n ↦ Rminus (ε n)) atTop (𝓝 0) :=
    (tendsto_taylor_two_peano hg x).comp (by simpa using hε_lim.neg)
  have hrew : (fun n ↦ discreteInteriorOp ((N n : ℝ) * ε n) α γ (ε n) g x) =ᶠ[atTop]
      fun n ↦ α * g x +
        (-γ * ((N n : ℝ) * ε n ^ 2) + α * x - γ * ε n ^ 2) * deriv g x +
        (1 / 2 : ℝ) * (α * ((N n : ℝ) * ε n ^ 2) - γ * x * ε n ^ 2 + α * ε n ^ 2) *
          deriv (deriv g) x +
        scaledDepartureRate α γ (ε n) * ((N n : ℝ) * ε n ^ 2 + x * ε n + ε n ^ 2) *
          Rplus (ε n) +
        scaledArrivalRate α γ (ε n) * ((N n : ℝ) * ε n ^ 2 - x * ε n + ε n ^ 2) *
          Rminus (ε n) := by
    filter_upwards [hε_pos] with n hn
    have hne : ε n ≠ 0 := hn.ne'
    have hgp : g (x + ε n) = g x + deriv g x * ε n +
        (1 / 2 : ℝ) * deriv (deriv g) x * ε n ^ 2 + Rplus (ε n) * ε n ^ 2 := by
      dsimp [Rplus]; field_simp; ring
    have hgm : g (x - ε n) = g x - deriv g x * ε n +
        (1 / 2 : ℝ) * deriv (deriv g) x * ε n ^ 2 + Rminus (ε n) * ε n ^ 2 := by
      rw [show x - ε n = x + (-ε n) by ring]; dsimp [Rminus, Rplus]; field_simp; ring
    rw [discreteInteriorOp_def, hgp, hgm, scaledArrivalRate_def, scaledDepartureRate_def]
    field_simp; ring
  rw [tendsto_congr' hrew,
    spiderFokkerPlanckOp_eq_expanded α _ _ (hg.contDiffAt.differentiableAt (by decide)),
    Real.sq_sqrt (spiderSigmaSq_pos hα hν).le, spiderSigmaSq_def, spiderBeta_def]
  have htar : α * g x + α * (x - γ * ν / α) * deriv g x +
      1 / 2 * (α * ν) * deriv (deriv g) x =
      α * g x + (-γ * ν + α * x - γ * 0 ^ 2) * deriv g x +
        (1 / 2 : ℝ) * (α * ν - γ * x * 0 ^ 2 + α * 0 ^ 2) * deriv (deriv g) x +
        (α / 2 - γ / 2 * 0) * (ν + x * 0 + 0 ^ 2) * 0 +
        (α / 2 + γ / 2 * 0) * (ν - x * 0 + 0 ^ 2) * 0 := by
    have hα0 : α ≠ 0 := hα.ne'
    field_simp; ring
  rw [htar]
  have hε2 : Tendsto (fun n ↦ ε n ^ 2) atTop (𝓝 (0 ^ 2)) := hε_lim.pow 2
  have hmu : Tendsto (fun n ↦ scaledDepartureRate α γ (ε n)) atTop (𝓝 (α / 2 - γ / 2 * 0)) := by
    simp only [scaledDepartureRate_def]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_lim)
  have hlam : Tendsto (fun n ↦ scaledArrivalRate α γ (ε n)) atTop (𝓝 (α / 2 + γ / 2 * 0)) := by
    simp only [scaledArrivalRate_def]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hε_lim)
  refine (((tendsto_const_nhds.add ?_).add ?_).add ?_).add ?_
  · exact (((tendsto_const_nhds.mul hν_lim).add tendsto_const_nhds).sub
      (tendsto_const_nhds.mul hε2)).mul tendsto_const_nhds
  · exact (tendsto_const_nhds.mul (((tendsto_const_nhds.mul hν_lim).sub
      (tendsto_const_nhds.mul hε2)).add (tendsto_const_nhds.mul hε2))).mul tendsto_const_nhds
  · exact (hmu.mul ((hν_lim.add (tendsto_const_nhds.mul hε_lim)).add hε2)).mul hRp
  · exact (hlam.mul ((hν_lim.sub (tendsto_const_nhds.mul hε_lim)).add hε2)).mul hRm

/-- Origin reflection scaling limit: multiplying the empty-state forward rate balance by
$\epsilon_n$ sends the rescaled RHS to
$-\sum_{l} (\alpha \beta g_l(0) - (\sigma^2 / 2) g_l'(0^+))$ under $\epsilon_n \to 0^+$ and
$N_n \epsilon_n^2 \to \nu > 0$. -/
theorem tendsto_discreteOriginReflection {d : ℕ} {g : Fin d → ℝ → ℝ} {g' : Fin d → ℝ}
    (hg : ∀ l : Fin d, HasDerivWithinAt (g l) (g' l) (Ici 0) 0)
    {N : ℕ → ℕ} {ε : ℕ → ℝ} {α γ ν : ℝ} (hα : 0 < α)
    (hε_pos : ∀ᶠ n in atTop, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hν_lim : Tendsto (fun n ↦ (N n : ℝ) * ε n ^ 2) atTop (𝓝 ν)) :
    Tendsto (fun n ↦ ε n *
      (scaledDepartureRate α γ (ε n) * (((N n : ℝ) * ε n + ε n) / ε n) * ∑ l : Fin d, g l (ε n) -
        scaledArrivalRate α γ (ε n) * (((N n : ℝ) * ε n) / ε n) * ∑ l : Fin d, g l 0))
      atTop (𝓝 (-∑ l : Fin d, (α * spiderBeta α γ ν * g l 0 -
        (spiderSigmaSq α ν / 2) * g' l))) := by
  have hslope : ∀ l : Fin d,
      Tendsto (fun n ↦ (g l (ε n) - g l 0) / ε n) atTop (𝓝 (g' l)) := by
    intro l
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hg l)
    have hmap : Tendsto ε atTop (𝓝[Ici 0 \ {0}] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hε_lim, hε_pos.mono fun _ hn ↦ ⟨hn.le, hn.ne'⟩⟩
    exact (hd.comp hmap).congr fun n ↦ by simp [Function.comp_apply, slope_def_field]
  have hrew : (fun n ↦ ε n *
      (scaledDepartureRate α γ (ε n) * (((N n : ℝ) * ε n + ε n) / ε n) * ∑ l : Fin d, g l (ε n) -
        scaledArrivalRate α γ (ε n) * (((N n : ℝ) * ε n) / ε n) * ∑ l : Fin d, g l 0))
      =ᶠ[atTop] fun n ↦ ∑ l : Fin d,
        ((-γ * ((N n : ℝ) * ε n ^ 2) + scaledDepartureRate α γ (ε n) * ε n) * g l 0 +
          scaledDepartureRate α γ (ε n) * ((N n : ℝ) * ε n ^ 2 + ε n ^ 2) *
            ((g l (ε n) - g l 0) / ε n)) := by
    filter_upwards [hε_pos] with n hn
    have hne : ε n ≠ 0 := hn.ne'
    have hsum_rew : ∑ l : Fin d, g l (ε n) =
        ∑ l : Fin d, (g l 0 + ε n * ((g l (ε n) - g l 0) / ε n)) :=
      Finset.sum_congr rfl fun l _ ↦ by field_simp; ring
    rw [hsum_rew, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [scaledArrivalRate_def, scaledDepartureRate_def]; field_simp; ring
  rw [tendsto_congr' hrew, ← Finset.sum_neg_distrib]
  refine tendsto_finsetSum Finset.univ fun l _ ↦ ?_
  rw [mul_spiderBeta hα.ne', spiderSigmaSq_def,
    show -(γ * ν * g l 0 - α * ν / 2 * g' l) =
      (-γ * ν + (α / 2 - γ / 2 * 0) * 0) * g l 0 +
        (α / 2 - γ / 2 * 0) * (ν + 0 ^ 2) * g' l by ring]
  have hmu : Tendsto (fun n ↦ scaledDepartureRate α γ (ε n)) atTop (𝓝 (α / 2 - γ / 2 * 0)) := by
    simp only [scaledDepartureRate_def]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_lim)
  exact (((tendsto_const_nhds.mul hν_lim).add (hmu.mul hε_lim)).mul tendsto_const_nhds).add
    ((hmu.mul (hν_lim.add (hε_lim.pow 2))).mul (hslope l))

/-- Origin ray-switching scaling limit (Eq. ): dividing the
level-$1$ forward equation RHS by $N_n$ yields $(\alpha / 2) (\sum_l C_{l, j} f_l(0) - f_j(0))$ as
$\epsilon_n \to 0^+$ and $N_n \to +\infty$, which vanishes if and only if
$f_j(0) = \sum_l C_{l, j} f_l(0)$. -/
theorem tendsto_discreteOriginSwitching {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ)
    {f : Fin d → ℝ → ℝ} (j : Fin d) (hfj : ContinuousWithinAt (f j) (Ici 0) 0)
    {N : ℕ → ℕ} {ε : ℕ → ℝ} (α γ : ℝ)
    (hε_nonneg : ∀ᶠ n in atTop, 0 ≤ ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (hN_lim : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop) :
    Tendsto (fun n ↦ (1 / (N n : ℝ)) *
      (scaledDepartureRate α γ (ε n) * ((N n : ℝ) + 2) * f j (2 * ε n) +
        (∑ l : Fin d, C l j * scaledArrivalRate α γ (ε n) * (N n : ℝ) * f l 0) -
        (scaledArrivalRate α γ (ε n) * ((N n : ℝ) - 1) +
          scaledDepartureRate α γ (ε n) * ((N n : ℝ) + 1)) * f j (ε n)))
      atTop (𝓝 ((α / 2) * ((∑ l : Fin d, C l j * f l 0) - f j 0))) := by
  have hinvN : Tendsto (fun n ↦ (N n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN_lim
  have hf1 : Tendsto (fun n ↦ f j (ε n)) atTop (𝓝 (f j 0)) :=
    hfj.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hε_lim, hε_nonneg⟩)
  have hf2 : Tendsto (fun n ↦ f j (2 * ε n)) atTop (𝓝 (f j 0)) :=
    hfj.tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨by simpa using tendsto_const_nhds.mul hε_lim,
        hε_nonneg.mono fun _ hn ↦ mul_nonneg zero_le_two hn⟩)
  have hrew : (fun n ↦ (1 / (N n : ℝ)) *
      (scaledDepartureRate α γ (ε n) * ((N n : ℝ) + 2) * f j (2 * ε n) +
        (∑ l : Fin d, C l j * scaledArrivalRate α γ (ε n) * (N n : ℝ) * f l 0) -
        (scaledArrivalRate α γ (ε n) * ((N n : ℝ) - 1) +
          scaledDepartureRate α γ (ε n) * ((N n : ℝ) + 1)) * f j (ε n))) =ᶠ[atTop]
      fun n ↦ scaledDepartureRate α γ (ε n) * (1 + 2 * (N n : ℝ)⁻¹) * f j (2 * ε n) +
        scaledArrivalRate α γ (ε n) * (∑ l : Fin d, C l j * f l 0) -
        (α - γ * ε n * (N n : ℝ)⁻¹) * f j (ε n) := by
    filter_upwards [hN_lim.eventually_gt_atTop 0] with n hn
    have hne : (N n : ℝ) ≠ 0 := hn.ne'
    have hsum : (∑ l : Fin d, C l j * scaledArrivalRate α γ (ε n) * (N n : ℝ) * f l 0) =
        scaledArrivalRate α γ (ε n) * (N n : ℝ) * ∑ l : Fin d, C l j * f l 0 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    have hdiag : scaledArrivalRate α γ (ε n) * ((N n : ℝ) - 1) +
        scaledDepartureRate α γ (ε n) * ((N n : ℝ) + 1) = α * (N n : ℝ) - γ * ε n := by
      rw [scaledArrivalRate_def, scaledDepartureRate_def]; ring
    rw [hsum, hdiag]; field_simp
  rw [tendsto_congr' hrew, show α / 2 * ((∑ l : Fin d, C l j * f l 0) - f j 0) =
      (α / 2 - γ / 2 * 0) * (1 + 2 * 0) * f j 0 +
        (α / 2 + γ / 2 * 0) * (∑ l : Fin d, C l j * f l 0) -
        (α - γ * 0 * 0) * f j 0 by ring]
  have hmu : Tendsto (fun n ↦ scaledDepartureRate α γ (ε n)) atTop (𝓝 (α / 2 - γ / 2 * 0)) := by
    simp only [scaledDepartureRate_def]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_lim)
  have hlam : Tendsto (fun n ↦ scaledArrivalRate α γ (ε n)) atTop (𝓝 (α / 2 + γ / 2 * 0)) := by
    simp only [scaledArrivalRate_def]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hε_lim)
  exact (((hmu.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hinvN))).mul hf2).add
    (hlam.mul tendsto_const_nhds)).sub
    ((tendsto_const_nhds.sub ((tendsto_const_nhds.mul hε_lim).mul hinvN)).mul hf1)

/-- Top reflecting-boundary scaling limit (Eq. ): dividing the
level-$N_n$ forward equation RHS by $N_n$ yields $-\alpha L$ whenever $g(x) \to L$ as
$x \to +\infty$ under $\epsilon_n \to 0^+$, $N_n \to +\infty$, and $N_n \epsilon_n \to +\infty$.
For $\alpha > 0$, vanishing of this limit forces $\lim_{x \to +\infty} g(x) = 0$. -/
theorem tendsto_discreteTopBoundary {g : ℝ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    {N : ℕ → ℕ} {ε : ℕ → ℝ} (α γ : ℝ)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (hN_lim : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop)
    (hNε_lim : Tendsto (fun n ↦ (N n : ℝ) * ε n) atTop atTop) :
    Tendsto (fun n ↦ (1 / (N n : ℝ)) *
      (scaledArrivalRate α γ (ε n) * g ((N n : ℝ) * ε n - ε n) -
        scaledDepartureRate α γ (ε n) * (2 * (N n : ℝ)) * g ((N n : ℝ) * ε n)))
      atTop (𝓝 (-(α * L))) := by
  have hinvN : Tendsto (fun n ↦ (N n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hN_lim
  have hNε_sub : Tendsto (fun n ↦ (N n : ℝ) * ε n - ε n) atTop atTop := by
    simpa [sub_eq_add_neg] using hNε_lim.atTop_add hε_lim.neg
  have hg1 : Tendsto (fun n ↦ g ((N n : ℝ) * ε n - ε n)) atTop (𝓝 L) := hg.comp hNε_sub
  have hg2 : Tendsto (fun n ↦ g ((N n : ℝ) * ε n)) atTop (𝓝 L) := hg.comp hNε_lim
  have hrew : (fun n ↦ (1 / (N n : ℝ)) *
      (scaledArrivalRate α γ (ε n) * g ((N n : ℝ) * ε n - ε n) -
        scaledDepartureRate α γ (ε n) * (2 * (N n : ℝ)) * g ((N n : ℝ) * ε n))) =ᶠ[atTop]
      fun n ↦ scaledArrivalRate α γ (ε n) * (N n : ℝ)⁻¹ * g ((N n : ℝ) * ε n - ε n) -
        2 * scaledDepartureRate α γ (ε n) * g ((N n : ℝ) * ε n) := by
    filter_upwards [hN_lim.eventually_gt_atTop 0] with n hn
    have hne : (N n : ℝ) ≠ 0 := hn.ne'
    field_simp
  rw [tendsto_congr' hrew, show -(α * L) =
      (α / 2 + γ / 2 * 0) * 0 * L - 2 * (α / 2 - γ / 2 * 0) * L by ring]
  have hlam : Tendsto (fun n ↦ scaledArrivalRate α γ (ε n)) atTop (𝓝 (α / 2 + γ / 2 * 0)) := by
    simp only [scaledArrivalRate_def]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hε_lim)
  have hmu : Tendsto (fun n ↦ scaledDepartureRate α γ (ε n)) atTop (𝓝 (α / 2 - γ / 2 * 0)) := by
    simp only [scaledDepartureRate_def]
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hε_lim)
  exact ((hlam.mul hinvN).mul hg1).sub ((tendsto_const_nhds.mul hmu).mul hg2)

end SpiderDiffusionPDE

/-! ### 3. Origin probability-current conservation and cumulative radial density -/

section CurrentBalanceAndCumulativeDensity

/-- For any row-stochastic switching matrix $C$ and origin values
$v : \mathrm{Fin}\, d \to \mathbb{R}$, the switching relation $v_j = \sum_{l} C_{l, j} v_l$ is
equivalent to equality between the incoming probability intensity $\sum_{l \ne j} C_{l, j} v_l$
and the outgoing probability intensity $\sum_{l \ne j} C_{j, l} v_j$. -/
theorem originSwitching_iff_currentBalance {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : ProbabilityTheory.IsStochasticMatrix C) (v : Fin d → ℝ) (j : Fin d) :
    v j = (∑ l : Fin d, C l j * v l) ↔
      ∑ l ∈ Finset.univ.erase j, C l j * v l = ∑ l ∈ Finset.univ.erase j, C j l * v j := by
  have hsplit_in : ∑ l : Fin d, C l j * v l =
      C j j * v j + ∑ l ∈ Finset.univ.erase j, C l j * v l :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
  have hrow : ∑ l : Fin d, C j l * v j = v j := by
    rw [← Finset.sum_mul, hC.row_sum j, one_mul]
  have hsplit_out : C j j * v j + ∑ l ∈ Finset.univ.erase j, C j l * v j =
      ∑ l : Fin d, C j l * v j :=
    Finset.add_sum_erase _ (fun l ↦ C j l * v j) (Finset.mem_univ j)
  rw [hrow] at hsplit_out
  rw [hsplit_in]
  exact ⟨fun hv ↦ by linarith, fun hbal ↦ by linarith⟩

/-- Cumulative radial transition density $h(x, t) = \sum_{j=1}^d f(x, j, t)$ summed across all
rays of the star graph. -/
def cumulativeSpiderDensity (d : ℕ) (f : ℝ → Fin d → ℝ → ℝ) (x t : ℝ) : ℝ :=
  ∑ j : Fin d, f x j t

/-- Definitional expansion of `cumulativeSpiderDensity`. -/
theorem cumulativeSpiderDensity_def (d : ℕ) (f : ℝ → Fin d → ℝ → ℝ) (x t : ℝ) :
    cumulativeSpiderDensity d f x t = ∑ j : Fin d, f x j t := by rfl

/-- Linearity of `spiderFokkerPlanckOp` over finite sums when each summand is differentiable on
$(0, \infty)$ and its derivative is differentiable at $x > 0$. -/
theorem spiderFokkerPlanckOp_finset_sum {ι : Type*} (s : Finset ι) (α β σ : ℝ)
    {g : ι → ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hg1 : ∀ i ∈ s, ∀ ⦃y : ℝ⦄, 0 < y → DifferentiableAt ℝ (g i) y)
    (hg2 : ∀ i ∈ s, DifferentiableAt ℝ (deriv (g i)) x) :
    spiderFokkerPlanckOp α β σ (fun y ↦ ∑ i ∈ s, g i y) x =
      ∑ i ∈ s, spiderFokkerPlanckOp α β σ (g i) x := by
  have hsum_diff : DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, g i y) x :=
    DifferentiableAt.fun_sum fun i hi ↦ hg1 i hi hx
  rw [spiderFokkerPlanckOp_eq_expanded α β σ hsum_diff]
  have hderiv1 : deriv (fun y ↦ ∑ i ∈ s, g i y) =ᶠ[𝓝 x]
      fun y ↦ ∑ i ∈ s, deriv (g i) y := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_fun_sum fun i hi ↦ hg1 i hi hy
  have hderiv2_pt : deriv (deriv (fun y ↦ ∑ i ∈ s, g i y)) x =
      ∑ i ∈ s, deriv (deriv (g i)) x := by
    rw [hderiv1.deriv_eq, deriv_fun_sum hg2]
  rw [hderiv1.self_of_nhds, hderiv2_pt, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (spiderFokkerPlanckOp_eq_expanded α β σ (hg1 i hi hx)).symm

/-- Reflected Ornstein--Uhlenbeck Fokker--Planck PDE for the cumulative radial density
$h(x, t) = \sum_{j=1}^d f(x, j, t)$ on $(0, \infty) \times (0, \infty)$. -/
theorem hasDerivAt_cumulativeSpiderDensity {d : ℕ} {α β σ : ℝ} {C : Matrix (Fin d) (Fin d) ℝ}
    {f : ℝ → Fin d → ℝ → ℝ} (hf : IsSpiderDiffusionDensity d α β σ C f)
    {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun s ↦ cumulativeSpiderDensity d f x s)
      (spiderFokkerPlanckOp α β σ (fun y ↦ cumulativeSpiderDensity d f y t) x) t := by
  simp only [cumulativeSpiderDensity_def]
  rw [spiderFokkerPlanckOp_finset_sum Finset.univ α β σ hx
    (fun j _ _ hy ↦ (hf.interior_pde hy ht j).1) (fun j _ ↦ (hf.interior_pde hx ht j).2.1)]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf.interior_pde hx ht j).2.2

/-- Origin reflection boundary condition
$\alpha \beta h(0, t) - \frac{\sigma^2}{2} \partial_{x^+} h(0, t) = 0$ for the cumulative radial
density $h(x, t)$. -/
theorem cumulativeSpiderDensity_origin_reflection {d : ℕ} {α β σ : ℝ}
    {C : Matrix (Fin d) (Fin d) ℝ} {f : ℝ → Fin d → ℝ → ℝ}
    (hf : IsSpiderDiffusionDensity d α β σ C f) {t : ℝ} (ht : 0 < t) :
    α * β * cumulativeSpiderDensity d f 0 t -
      (σ ^ 2 / 2) * derivWithin (fun y ↦ cumulativeSpiderDensity d f y t) (Ici 0) 0 = 0 := by
  have hd_sum : HasDerivWithinAt (fun y ↦ cumulativeSpiderDensity d f y t)
      (∑ l : Fin d, derivWithin (fun y ↦ f y l t) (Ici 0) 0) (Ici 0) 0 := by
    simp only [cumulativeSpiderDensity_def]
    exact HasDerivWithinAt.fun_sum fun l _ ↦ (hf.origin_diffWithin ht l).hasDerivWithinAt
  rw [hd_sum.derivWithin (uniqueDiffWithinAt_Ici 0), cumulativeSpiderDensity_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact hf.origin_reflection ht

/-- Decay at $+\infty$ for the cumulative radial density:
$\lim_{x \to +\infty} h(x, t) = 0$ for every $t > 0$. -/
theorem tendsto_cumulativeSpiderDensity_atTop {d : ℕ} {α β σ : ℝ}
    {C : Matrix (Fin d) (Fin d) ℝ} {f : ℝ → Fin d → ℝ → ℝ}
    (hf : IsSpiderDiffusionDensity d α β σ C f) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x ↦ cumulativeSpiderDensity d f x t) atTop (𝓝 0) := by
  simp only [cumulativeSpiderDensity_def]
  simpa using tendsto_finsetSum Finset.univ fun j _ ↦ hf.tendsto_atTop ht j

end CurrentBalanceAndCumulativeDensity

/-! ### 4. Time-dependent reflected Ornstein--Uhlenbeck transition density witness ($\beta = 0$) -/

section ZeroDriftTransitionWitness

/-- Transient variance $s(t) = \frac{\sigma^2}{2 \alpha} (1 - e^{-2 \alpha t})$. -/
def spiderTransientVar (α σ t : ℝ) : ℝ := (σ ^ 2 / (2 * α)) * (1 - Real.exp (-2 * α * t))

/-- Definitional expansion of `spiderTransientVar`. -/
theorem spiderTransientVar_def (α σ t : ℝ) :
    spiderTransientVar α σ t = (σ ^ 2 / (2 * α)) * (1 - Real.exp (-2 * α * t)) := by rfl

/-- Agreement of `spiderTransientVar` with `ProbabilityTheory.ornsteinUhlenbeckVar`. -/
theorem spiderTransientVar_eq_ornsteinUhlenbeckVar {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (σ : ℝ) :
    spiderTransientVar α σ t = (ProbabilityTheory.ornsteinUhlenbeckVar α σ t : ℝ) := by
  rw [spiderTransientVar_def, ProbabilityTheory.coe_ornsteinUhlenbeckVar hα ht σ]

/-- Strict positivity $s(t) > 0$ of `spiderTransientVar` for $\alpha > 0, \sigma > 0, t > 0$. -/
theorem spiderTransientVar_pos {α σ t : ℝ} (hα : 0 < α) (hσ : 0 < σ) (ht : 0 < t) :
    0 < spiderTransientVar α σ t := by
  rw [spiderTransientVar_def]
  refine mul_pos (div_pos (sq_pos_of_pos hσ) (by positivity)) ?_
  linarith [Real.exp_lt_one_iff.mpr (show -2 * α * t < 0 by nlinarith)]

/-- Time ODE $s'(t) = \sigma^2 - 2 \alpha s(t)$ for `spiderTransientVar` when $\alpha \ne 0$. -/
theorem hasDerivAt_spiderTransientVar {α : ℝ} (hα : α ≠ 0) (σ t : ℝ) :
    HasDerivAt (spiderTransientVar α σ) (σ ^ 2 - 2 * α * spiderTransientVar α σ t) t := by
  have hexp : HasDerivAt (fun u ↦ Real.exp (-2 * α * u))
      (Real.exp (-2 * α * t) * (-2 * α)) t :=
    (show HasDerivAt (fun u : ℝ ↦ -2 * α * u) (-2 * α) t by
      simpa using (hasDerivAt_id t).const_mul (-2 * α)).exp
  have h1 := ((hexp.const_sub 1).const_mul (σ ^ 2 / (2 * α)))
  rw [show spiderTransientVar α σ =
      fun u ↦ (σ ^ 2 / (2 * α)) * (1 - Real.exp (-2 * α * u)) by
    ext u; exact spiderTransientVar_def α σ u]
  exact h1.congr_deriv (by field_simp; ring)

/-- Explicit time-dependent reflected Ornstein--Uhlenbeck spider density when $\beta = 0$:
$f(x, j, t) = \pi_j \frac{2}{\sqrt{2 \pi s(t)}} \exp(-x^2 / (2 s(t)))$ on $[0, \infty)$. -/
def reflectedZeroDriftSpiderKernel (d : ℕ) (α σ : ℝ) (π : Fin d → ℝ)
    (x : ℝ) (j : Fin d) (t : ℝ) : ℝ :=
  π j * (2 / Real.sqrt (2 * Real.pi * spiderTransientVar α σ t)) *
    Real.exp (-(x ^ 2) / (2 * spiderTransientVar α σ t))

/-- Definitional expansion of `reflectedZeroDriftSpiderKernel`. -/
theorem reflectedZeroDriftSpiderKernel_def (d : ℕ) (α σ : ℝ) (π : Fin d → ℝ)
    (x : ℝ) (j : Fin d) (t : ℝ) :
    reflectedZeroDriftSpiderKernel d α σ π x j t =
      π j * (2 / Real.sqrt (2 * Real.pi * spiderTransientVar α σ t)) *
        Real.exp (-(x ^ 2) / (2 * spiderTransientVar α σ t)) := by rfl

/-- First spatial derivative of $\exp(-x^2 / (2 s))$. -/
private lemma hasDerivAt_gaussian_exp (s x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (-(y ^ 2) / (2 * s)))
      ((-x / s) * Real.exp (-(x ^ 2) / (2 * s))) x := by
  by_cases hs : s = 0
  · subst hs; simp [hasDerivAt_const]
  · have hq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / (2 * s)) (-x / s) x := by
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      convert h2.neg.div_const (2 * s) using 1; field_simp
    simpa [mul_comm] using hq.exp

/-- Second spatial derivative of $c \exp(-x^2 / (2 s))$. -/
private lemma hasDerivAt_deriv_gaussian_exp (c : ℝ) {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    HasDerivAt (deriv (fun y ↦ c * Real.exp (-(y ^ 2) / (2 * s))))
      (c * ((x ^ 2 - s) / s ^ 2) * Real.exp (-(x ^ 2) / (2 * s))) x := by
  rw [show deriv (fun y ↦ c * Real.exp (-(y ^ 2) / (2 * s))) =
      fun y ↦ c * ((-y / s) * Real.exp (-(y ^ 2) / (2 * s))) by
    ext y; exact ((hasDerivAt_gaussian_exp s y).const_mul c).deriv]
  have hlin : HasDerivAt (fun y : ℝ ↦ -y / s) (-1 / s) x := by
    simpa [neg_div] using (hasDerivAt_id x).neg.div_const s
  convert ((hlin.mul (hasDerivAt_gaussian_exp s x)).const_mul c) using 1
  field_simp; ring

/-- Time derivative of $(2 / \sqrt{2 \pi s(t)}) \exp(-x^2 / (2 s(t)))$ at $t > 0$. -/
private lemma hasDerivAt_gaussian_time {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ (2 / Real.sqrt (2 * Real.pi * spiderTransientVar α σ u)) *
        Real.exp (-(x ^ 2) / (2 * spiderTransientVar α σ u)))
      ((2 / Real.sqrt (2 * Real.pi * spiderTransientVar α σ t)) *
        Real.exp (-(x ^ 2) / (2 * spiderTransientVar α σ t)) *
        ((σ ^ 2 - 2 * α * spiderTransientVar α σ t) *
          (x ^ 2 - spiderTransientVar α σ t) / (2 * spiderTransientVar α σ t ^ 2))) t := by
  set s := spiderTransientVar α σ
  have hs_pos : 0 < s t := spiderTransientVar_pos hα hσ ht
  have h2pis_pos : 0 < 2 * Real.pi * s t := by positivity
  have hs' : HasDerivAt s (σ ^ 2 - 2 * α * s t) t := hasDerivAt_spiderTransientVar hα.ne' σ t
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (2 * Real.pi * s u))
      ((2 * Real.pi * (σ ^ 2 - 2 * α * s t)) / (2 * Real.sqrt (2 * Real.pi * s t))) t :=
    (hs'.const_mul (2 * Real.pi)).sqrt h2pis_pos.ne'
  have hpref : HasDerivAt (fun u ↦ 2 / Real.sqrt (2 * Real.pi * s u))
      (-(2 / Real.sqrt (2 * Real.pi * s t)) *
        ((σ ^ 2 - 2 * α * s t) / (2 * s t))) t := by
    have hinv := (hsqrt.inv (Real.sqrt_pos.mpr h2pis_pos).ne').const_mul 2
    rw [show (fun u ↦ 2 / Real.sqrt (2 * Real.pi * s u)) =
      fun u ↦ 2 * (Real.sqrt (2 * Real.pi * s u))⁻¹ by ext u; rw [div_eq_mul_inv]]
    refine hinv.congr_deriv ?_
    rw [Real.sq_sqrt h2pis_pos.le]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hst : s t ≠ 0 := hs_pos.ne'
    have hsq0 : Real.sqrt (2 * Real.pi * s t) ≠ 0 := (Real.sqrt_pos.mpr h2pis_pos).ne'
    field_simp
  have hexp : HasDerivAt (fun u ↦ Real.exp (-(x ^ 2) / (2 * s u)))
      (Real.exp (-(x ^ 2) / (2 * s t)) *
        (x ^ 2 * (σ ^ 2 - 2 * α * s t) / (2 * s t ^ 2))) t := by
    have hinv := ((hs'.const_mul 2).inv (by positivity)).const_mul (-(x ^ 2))
    have hquot : HasDerivAt (fun u ↦ -(x ^ 2) / (2 * s u))
        (x ^ 2 * (σ ^ 2 - 2 * α * s t) / (2 * s t ^ 2)) t := by
      rw [show (fun u ↦ -(x ^ 2) / (2 * s u)) = fun u ↦ -(x ^ 2) * (2 * s u)⁻¹ by
        ext u; rw [div_eq_mul_inv]]
      refine hinv.congr_deriv ?_
      have hst : s t ≠ 0 := hs_pos.ne'
      field_simp
    exact hquot.exp
  refine (hpref.mul hexp).congr_deriv ?_
  have hst : s t ≠ 0 := hs_pos.ne'
  field_simp; ring

/-- `reflectedZeroDriftSpiderKernel` is a genuine time-dependent solution of
`IsSpiderDiffusionDensity d α 0 σ C` whenever $\alpha > 0$, $\sigma > 0$, and $\pi$ is a
stationary measure of $C$. -/
theorem isSpiderDiffusionDensity_reflectedZeroDriftSpiderKernel {d : ℕ} {α σ : ℝ}
    {C : Matrix (Fin d) (Fin d) ℝ} {π : Fin d → ℝ}
    (hα : 0 < α) (hσ : 0 < σ) (hπ : ProbabilityTheory.IsStationaryMeasure C π) :
    IsSpiderDiffusionDensity d α 0 σ C (reflectedZeroDriftSpiderKernel d α σ π) where
  interior_pde x _hx t ht j := by
    let s := spiderTransientVar α σ t
    have hs_pos : 0 < s := spiderTransientVar_pos hα hσ ht
    let c := π j * (2 / Real.sqrt (2 * Real.pi * s))
    have hd1 : HasDerivAt (fun y ↦ reflectedZeroDriftSpiderKernel d α σ π y j t)
        (c * ((-x / s) * Real.exp (-(x ^ 2) / (2 * s)))) x := by
      simpa [reflectedZeroDriftSpiderKernel_def, c, s, mul_assoc] using
        (hasDerivAt_gaussian_exp s x).const_mul c
    have hd2 : HasDerivAt (deriv (fun y ↦ reflectedZeroDriftSpiderKernel d α σ π y j t))
        (c * ((x ^ 2 - s) / s ^ 2) * Real.exp (-(x ^ 2) / (2 * s))) x := by
      simpa [reflectedZeroDriftSpiderKernel_def, c, s, mul_assoc] using
        hasDerivAt_deriv_gaussian_exp c hs_pos.ne' x
    refine ⟨hd1.differentiableAt, hd2.differentiableAt, ?_⟩
    rw [spiderFokkerPlanckOp_eq_expanded α 0 σ hd1.differentiableAt, hd1.deriv, hd2.deriv]
    have htime : HasDerivAt (fun u ↦ reflectedZeroDriftSpiderKernel d α σ π x j u)
        (π j * ((2 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(x ^ 2) / (2 * s)) *
          ((σ ^ 2 - 2 * α * s) * (x ^ 2 - s) / (2 * s ^ 2)))) t := by
      rw [show (fun u ↦ reflectedZeroDriftSpiderKernel d α σ π x j u) =
        fun u ↦ π j * ((2 / Real.sqrt (2 * Real.pi * spiderTransientVar α σ u)) *
          Real.exp (-(x ^ 2) / (2 * spiderTransientVar α σ u))) by
        ext u; rw [reflectedZeroDriftSpiderKernel_def, mul_assoc]]
      exact (hasDerivAt_gaussian_time hα hσ x ht).const_mul (π j)
    refine htime.congr_deriv ?_
    rw [reflectedZeroDriftSpiderKernel_def]; dsimp [c, s]
    have hs0 : spiderTransientVar α σ t ≠ 0 := hs_pos.ne'
    field_simp; ring
  origin_diffWithin t _ht j := by
    let s := spiderTransientVar α σ t
    let c := π j * (2 / Real.sqrt (2 * Real.pi * s))
    have hd0 : HasDerivAt (fun y ↦ reflectedZeroDriftSpiderKernel d α σ π y j t)
        (c * ((-0 / s) * Real.exp (-(0 ^ 2) / (2 * s)))) 0 := by
      simpa [reflectedZeroDriftSpiderKernel_def, c, s, mul_assoc] using
        (hasDerivAt_gaussian_exp s 0).const_mul c
    exact hd0.differentiableAt.differentiableWithinAt
  origin_reflection t _ht := by
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    let s := spiderTransientVar α σ t
    let c := π l * (2 / Real.sqrt (2 * Real.pi * s))
    have hd0 : HasDerivAt (fun y ↦ reflectedZeroDriftSpiderKernel d α σ π y l t) 0 0 := by
      simpa [reflectedZeroDriftSpiderKernel_def, c, s, mul_assoc] using
        (hasDerivAt_gaussian_exp s 0).const_mul c
    rw [derivWithin_Ici_zero_eq_deriv hd0.differentiableAt, hd0.deriv]; ring
  origin_switching t _ht j := by
    simp only [reflectedZeroDriftSpiderKernel_def]
    have hstat : ∑ l : Fin d, π l * C l j = π j := by
      simpa [Matrix.vecMul, dotProduct] using
        congr_fun (ProbabilityTheory.isStationaryMeasure_iff C π |>.mp hπ) j
    rw [← hstat, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  tendsto_atTop t ht j := by
    let s := spiderTransientVar α σ t
    have hs_pos : 0 < s := spiderTransientVar_pos hα hσ ht
    let c := π j * (2 / Real.sqrt (2 * Real.pi * s))
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x ^ 2) / (2 * s))) atTop (𝓝 0) := by
      rw [Real.tendsto_exp_comp_nhds_zero]
      have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
      have hneg : Tendsto (fun x : ℝ ↦ (-1 / (2 * s)) * x ^ 2) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg
          (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (by positivity)) hsq
      exact hneg.congr fun x ↦ by ring
    simpa [reflectedZeroDriftSpiderKernel_def, c, s, mul_assoc] using hexp.const_mul c

/-- Nonnegativity of `reflectedZeroDriftSpiderKernel` when $\pi_j \ge 0$. -/
theorem reflectedZeroDriftSpiderKernel_nonneg {d : ℕ} (α σ : ℝ) {π : Fin d → ℝ}
    (hπ : ∀ j, 0 ≤ π j) (x : ℝ) (j : Fin d) (t : ℝ) :
    0 ≤ reflectedZeroDriftSpiderKernel d α σ π x j t := by
  rw [reflectedZeroDriftSpiderKernel_def]
  exact mul_nonneg (mul_nonneg (hπ j) (div_nonneg zero_le_two (Real.sqrt_nonneg _)))
    (Real.exp_nonneg _)

/-- Half-line Gaussian normalization: for every $t > 0$ and stationary probability distribution
$\pi$, the cumulative spider density of `reflectedZeroDriftSpiderKernel` integrates to $1$ on
$[0, \infty)$. -/
theorem integral_cumulativeSpiderDensity_reflectedZeroDriftSpiderKernel {d : ℕ} {α σ : ℝ}
    {π : Fin d → ℝ} (hα : 0 < α) (hσ : 0 < σ) (hπ_sum : ∑ j : Fin d, π j = 1)
    {t : ℝ} (ht : 0 < t) :
    ∫ x in Ici (0 : ℝ),
      cumulativeSpiderDensity d (reflectedZeroDriftSpiderKernel d α σ π) x t = 1 := by
  let s := spiderTransientVar α σ t
  have hs_pos : 0 < s := spiderTransientVar_pos hα hσ ht
  have hsum_eq : ∀ x : ℝ,
      cumulativeSpiderDensity d (reflectedZeroDriftSpiderKernel d α σ π) x t =
        (2 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(x ^ 2) / (2 * s)) := by
    intro x
    simp only [cumulativeSpiderDensity_def, reflectedZeroDriftSpiderKernel_def]
    rw [show ∑ j : Fin d, π j * (2 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(x ^ 2) / (2 * s)) =
        (∑ j : Fin d, π j) * ((2 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(x ^ 2) / (2 * s))) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring, hπ_sum, one_mul]
  simp_rw [hsum_eq]
  rw [integral_Ici_eq_integral_Ioi]
  let a := 1 / Real.sqrt (2 * s)
  have ha_pos : 0 < a := by positivity
  have hF_deriv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ TauCeti.Real.erf (a * y))
        ((2 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(x ^ 2) / (2 * s))) x := by
    intro x _
    have hcomp : HasDerivAt (fun y ↦ TauCeti.Real.erf (a * y))
        (2 / Real.sqrt Real.pi * Real.exp (-((a * x) ^ 2)) * a) x :=
      (TauCeti.Real.hasDerivAt_erf (a * x)).comp x
        (by simpa using (hasDerivAt_id x).const_mul a)
    refine hcomp.congr_deriv ?_
    have h2s_pos : 0 < 2 * s := by positivity
    have hsq_a : a ^ 2 = 1 / (2 * s) := by
      dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt h2s_pos.le]
    rw [show -((a * x) ^ 2) = -(x ^ 2) / (2 * s) by
        calc -((a * x) ^ 2) = -(a ^ 2 * x ^ 2) := by ring
          _ = -(x ^ 2) / (2 * s) := by rw [hsq_a]; ring,
      ← show Real.sqrt Real.pi * Real.sqrt (2 * s) = Real.sqrt (2 * Real.pi * s) by
        rw [← Real.sqrt_mul Real.pi_pos.le (2 * s)]; congr 1; ring]
    dsimp [a]; ring
  have hF_cont : ContinuousWithinAt (fun y ↦ TauCeti.Real.erf (a * y)) (Ici 0) 0 :=
    (TauCeti.Real.continuous_erf.comp (continuous_const.mul continuous_id)).continuousWithinAt
  have hF_lim : Tendsto (fun y ↦ TauCeti.Real.erf (a * y)) atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (Tendsto.const_mul_atTop ha_pos tendsto_id)
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ (2 / Real.sqrt (2 * Real.pi * s)) * Real.exp (-(x ^ 2) / (2 * s)) :=
    fun _ _ ↦ mul_nonneg (div_nonneg zero_le_two (Real.sqrt_nonneg _)) (Real.exp_nonneg _)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hF_cont hF_deriv hnonneg hF_lim]
  simp [TauCeti.Real.erf_zero]

end ZeroDriftTransitionWitness

end Papers.arxiv_2201_03977
