module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, "Semi-analytic PINN methods for singularly perturbed boundary value problems",
   arXiv:2208.09145, https://arxiv.org/abs/2208.09145v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09145.StationaryBurgersConvergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Enriched Two-Layer PINN for the Stationary 1D Viscous Burgers' Equation

This module formalizes the enriched semi-analytic PINN construction and residual analysis in
Subsection 3.2 of Gie, Hong, and Jung, *Semi-analytic PINN methods for singularly perturbed
boundary value problems* (`arXiv:2208.09145`), in Lean with standard axioms.

It establishes:

1. **Normalized/scaled nonlinear correctors and enriched Burgers PINN**:
   normalized corrector `burgersNormalizedCorrector`, network-scaled corrector
   `burgersScaledCorrector`, affine boundary lifting `burgersLifting`, enriched ansatz
   `enrichedBurgersPINN`, exact left Dirichlet boundary satisfaction
   $\widetilde{u}(0;\theta) = -1$ (when $\varphi(0) \ne 0$) and right boundary trace
   $\widetilde{u}(1;\theta) = -1 + \widetilde{\varphi}^*(1)$ (attaining $-1$ up to an
   exponentially small $O(e^{u^0(0)/\varepsilon})$ tail), and closed-form first and second
   derivatives.
2. **Equation `(3.26)` residual counterexample and $\varepsilon$-uniform residual bounds**:
   explicit refutation `not_burgers_paper_loss_formula` of the displayed PDE residual equality
   on the benchmark $f \equiv -1$, $\varepsilon = 10^{-4}$, the sharp repaired algebraic
   residual identity `burgersOp_enrichedBurgersPINN_sub`, collocation loss `enrichedBurgersLoss`,
   $\varepsilon$-uniform boundedness of both the repaired asymptotic residual, the exact
   compatible PDE residual, and the collocation loss across all
   $(\varepsilon, x) \in (0, 1] \times [0, 1]$, plus concrete non-vacuity instantiation on
   $f \equiv -1$.

## Main declarations

- `Papers.arxiv_2208_09145.burgersNormalizedCorrector`,
  `Papers.arxiv_2208_09145.burgersScaledCorrector`, `Papers.arxiv_2208_09145.burgersLifting`,
  `Papers.arxiv_2208_09145.burgersLifting_one_one`,
  `Papers.arxiv_2208_09145.enrichedBurgersPINN`,
  `Papers.arxiv_2208_09145.enrichedBurgersPINN_zero`,
  `Papers.arxiv_2208_09145.deriv_enrichedBurgersPINN`,
  `Papers.arxiv_2208_09145.iteratedDeriv_two_enrichedBurgersPINN`:
  normalized/scaled Burgers correctors, enriched two-layer ansatz, boundary conditions, and
  analytical derivatives `(3.18)`–`(3.22)`.
- `Papers.arxiv_2208_09145.burgersPaperLossRHS`,
  `Papers.arxiv_2208_09145.not_burgers_paper_loss_formula`,
  `Papers.arxiv_2208_09145.burgersOp_enrichedBurgersPINN_sub`,
  `Papers.arxiv_2208_09145.burgersRepairedAsymptoticResidual`,
  `Papers.arxiv_2208_09145.enrichedBurgersLoss`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_burgers_repaired_residual`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_burgers_exact_residual`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_enrichedBurgersLoss`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_burgers_exact_residual_const_neg_one`:
  residual formula counterexample, exact residual identity, $\varepsilon$-uniform residual and
  collocation-loss boundedness `(3.26)`, and benchmark instantiation.

## Source correspondence

From `ML_GHJ22.tex` (Subsection 3.2, lines 1461–1627, with
`(3.26)` at lines 1589–1611):

- Equations `(3.18)`–`(3.26)`: `burgersNormalizedCorrector`, `burgersNormalizedCorrector_zero`,
  `contDiffAt_burgersNormalizedCorrector`, `burgersScaledCorrector`, `burgersLifting`,
  `burgersLifting_one_one`, `enrichedBurgersPINN`, `contDiffAt_enrichedBurgersPINN`,
  `enrichedBurgersPINN_zero`, `enrichedBurgersPINN_one`, `deriv_enrichedBurgersPINN`,
  `iteratedDeriv_two_enrichedBurgersPINN`, `burgersPaperLossRHS`,
  `not_burgers_paper_loss_formula`, `burgersOp_enrichedBurgersPINN_sub`,
  `burgersRepairedAsymptoticResidual`, `enrichedBurgersLoss`, `enrichedBurgersLoss_nonneg`,
  `enrichedBurgersLoss_eq_zero_iff`, `exists_uniform_bound_burgers_repaired_residual`,
  `exists_uniform_bound_burgers_exact_residual`, `exists_uniform_bound_enrichedBurgersLoss`,
  `exists_uniform_bound_burgers_exact_residual_const_neg_one`.

## Formalization notes

In Subsection 3.2 (`arXiv:2208.09145v1`, lines 1589–1611), Equation `(3.26)` writes the PDE
residual $-\varepsilon\widetilde{u}_{xx} +
\widetilde{u}\widetilde{u}_x - f$ as
$-2\varepsilon\hat{u}_x - \varepsilon(x-1)\hat{u}_{xx} + ((x-1)\hat{u})_x((x-1)\hat{u} -
\widetilde{\varphi}^* - g) + (u^0 - u^0(0))\widetilde{\varphi}^*_x$. Compared with the exact
algebraic expansion (`burgersOp_enrichedBurgersPINN_sub`), the displayed right-hand side omits the
forcing term $-f$, flips the sign of $\widetilde{\varphi}^*$ inside $\widetilde{u} =
(x-1)\hat{u} + \widetilde{\varphi}^* - g$, and substitutes the asymptotic approximation
$(u^0 - u^0(0))\widetilde{\varphi}^*_x$ for
$(\widetilde{u} - u^0(0) - \varphi)\widetilde{\varphi}^*_x$
as an exact equality. On the paper's benchmark $f \equiv -1$, $\varepsilon = 10^{-4}$ at $x = 1/2$,
`not_burgers_paper_loss_formula` refutes the literal equality, while
`exists_uniform_bound_burgers_repaired_residual`, `exists_uniform_bound_burgers_exact_residual`,
and `exists_uniform_bound_enrichedBurgersLoss` establish $\varepsilon$-uniform boundedness of the
repaired asymptotic residual, compatible exact residual, and collocation loss. See
`Papers/arxiv_2208_09145/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_09145

open scoped BigOperators ContDiff Topology

/-- Normalized nonlinear boundary-layer corrector
$\widetilde{\varphi}(x) = \varphi(x) / \varphi(0)$ attaining $\widetilde{\varphi}(0) = 1$. -/
noncomputable def burgersNormalizedCorrector (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  burgersCorrector ε f x / burgersCorrector ε f 0

/-- Definitional unfolding of `burgersNormalizedCorrector`. -/
lemma burgersNormalizedCorrector_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    burgersNormalizedCorrector ε f x = burgersCorrector ε f x / burgersCorrector ε f 0 := rfl

/-- Pointwise evaluation of `burgersNormalizedCorrector`. -/
@[simp, grind =]
lemma burgersNormalizedCorrector_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    burgersNormalizedCorrector ε f x = burgersCorrector ε f x / burgersCorrector ε f 0 := rfl

/-- Normalization condition $\widetilde{\varphi}(0) = 1$ whenever $\varphi(0) \ne 0$. -/
@[grind =]
theorem burgersNormalizedCorrector_zero (ε : ℝ) {f : ℝ → ℝ}
    (hφ0 : burgersCorrector ε f 0 ≠ 0) :
    burgersNormalizedCorrector ε f 0 = 1 :=
  div_self hφ0

/-- Nonvanishing of $\varphi(0) = -1 - u^0(0)$ whenever $u^0(0) \ne 0$ and $u^0(0) \ne -1$. -/
theorem burgersCorrector_zero_ne_zero (ε : ℝ) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 ≠ 0) (hc₀_ne : burgersLimitSol f 0 ≠ -1) :
    burgersCorrector ε f 0 ≠ 0 := by
  rw [burgersCorrector_zero ε hc₀]
  intro h
  apply hc₀_ne
  linarith

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `burgersNormalizedCorrector ε f` at every $x \ge 0$ when
$\varepsilon > 0$ and $u^0(0) < 0$. -/
theorem contDiffAt_burgersNormalizedCorrector {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ ⊤ (burgersNormalizedCorrector ε f) x := by
  rw [funext (burgersNormalizedCorrector_def ε f)]
  exact (contDiffAt_burgersCorrector hε hc₀ hx).div_const _

/-- Network-scaled boundary-layer corrector
$\widetilde{\varphi}^*(x) = \widetilde{\varphi}(x)\hat{u}(0;\theta)$ used in the enriched
two-layer Burgers PINN ansatz. -/
noncomputable def burgersScaledCorrector {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ)
    (θ : TwoLayerParams N₁) (x : ℝ) : ℝ :=
  burgersNormalizedCorrector ε f x * twoLayerRaw θ 0

/-- Definitional unfolding of `burgersScaledCorrector`. -/
lemma burgersScaledCorrector_def {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ)
    (θ : TwoLayerParams N₁) (x : ℝ) :
    burgersScaledCorrector ε f θ x =
      burgersNormalizedCorrector ε f x * twoLayerRaw θ 0 := rfl

/-- Pointwise evaluation of `burgersScaledCorrector`. -/
@[simp, grind =]
lemma burgersScaledCorrector_apply {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ)
    (θ : TwoLayerParams N₁) (x : ℝ) :
    burgersScaledCorrector ε f θ x =
      burgersNormalizedCorrector ε f x * twoLayerRaw θ 0 := rfl

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `burgersScaledCorrector ε f θ` at every $x \ge 0$ when
$\varepsilon > 0$ and $u^0(0) < 0$. -/
theorem contDiffAt_burgersScaledCorrector {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) (θ : TwoLayerParams N₁) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ ⊤ (burgersScaledCorrector ε f θ) x := by
  rw [funext (burgersScaledCorrector_def ε f θ)]
  exact (contDiffAt_burgersNormalizedCorrector hε hc₀ hx).mul contDiffAt_const

/-- Exact second-order ODE satisfied by `burgersScaledCorrector ε f θ`:
$-\varepsilon \widetilde{\varphi}^*_{xx}(x) + (u^0(0) + \varphi(x))\widetilde{\varphi}^*_x(x) = 0$
for all $\varepsilon > 0$, $u^0(0) < 0$, and $x \ge 0$. -/
theorem burgersScaledCorrector_secondOrder_ode {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) (θ : TwoLayerParams N₁) {x : ℝ} (hx : 0 ≤ x) :
    -ε * iteratedDeriv 2 (burgersScaledCorrector ε f θ) x +
      (burgersLimitSol f 0 + burgersCorrector ε f x) *
        deriv (burgersScaledCorrector ε f θ) x = 0 := by
  by_cases hφ0 : burgersCorrector ε f 0 = 0
  · have hzero : burgersScaledCorrector ε f θ = fun _ ↦ 0 := by
      ext y; simp [hφ0]
    rw [hzero]; simp
  · have hfun : burgersScaledCorrector ε f θ =
        fun y ↦ (twoLayerRaw θ 0 / burgersCorrector ε f 0) * burgersCorrector ε f y := by
      ext y
      rw [burgersScaledCorrector_def, burgersNormalizedCorrector_def]
      ring
    have hd1 : deriv (burgersScaledCorrector ε f θ) x =
        (twoLayerRaw θ 0 / burgersCorrector ε f 0) * deriv (burgersCorrector ε f) x := by
      rw [hfun, deriv_const_mul_field]
    have hd2 : iteratedDeriv 2 (burgersScaledCorrector ε f θ) x =
        (twoLayerRaw θ 0 / burgersCorrector ε f 0) *
          iteratedDeriv 2 (burgersCorrector ε f) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hev : deriv (burgersScaledCorrector ε f θ) =
          fun y ↦ (twoLayerRaw θ 0 / burgersCorrector ε f 0) *
            deriv (burgersCorrector ε f) y := by
        ext y; rw [hfun, deriv_const_mul_field]
      rw [hev, deriv_const_mul_field]
    rw [hd1, hd2]
    have hode := burgersCorrector_secondOrder_ode hε hc₀ hx
    linear_combination (twoLayerRaw θ 0 / burgersCorrector ε f 0) * hode

/-- Affine boundary lifting $g(x) = (\beta - \alpha) x + \alpha$ for the enriched Burgers PINN. -/
def burgersLifting (α β x : ℝ) : ℝ :=
  (β - α) * x + α

/-- Definitional unfolding of `burgersLifting`. -/
lemma burgersLifting_def (α β x : ℝ) : burgersLifting α β x = (β - α) * x + α := rfl

/-- Pointwise evaluation of `burgersLifting`. -/
@[simp, grind =]
lemma burgersLifting_apply (α β x : ℝ) : burgersLifting α β x = (β - α) * x + α := rfl

/-- Specialization $g(x) = 1$ for symmetric unit boundary data $\alpha = \beta = 1$. -/
@[grind =]
theorem burgersLifting_one_one (x : ℝ) : burgersLifting 1 1 x = 1 := by
  rw [burgersLifting_def]; ring

/-- Semi-analytic enriched two-layer sigmoid PINN ansatz
$\widetilde{u}(x;\theta) = (x - 1)\hat{u}(x;\theta) + \widetilde{\varphi}^*(x) - g(x)$
for the stationary 1D viscous Burgers' equation with $\alpha = \beta = 1$. -/
noncomputable def enrichedBurgersPINN {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ)
    (θ : TwoLayerParams N₁) (x : ℝ) : ℝ :=
  (x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x

/-- Definitional unfolding of `enrichedBurgersPINN`. -/
lemma enrichedBurgersPINN_def {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ)
    (θ : TwoLayerParams N₁) (x : ℝ) :
    enrichedBurgersPINN ε f θ x =
      (x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x := rfl

/-- Pointwise evaluation of `enrichedBurgersPINN`. -/
@[simp, grind =]
lemma enrichedBurgersPINN_apply {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ)
    (θ : TwoLayerParams N₁) (x : ℝ) :
    enrichedBurgersPINN ε f θ x =
      (x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x := rfl

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `enrichedBurgersPINN ε f θ` at every $x \ge 0$ when
$\varepsilon > 0$ and $u^0(0) < 0$. -/
theorem contDiffAt_enrichedBurgersPINN {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) (θ : TwoLayerParams N₁) {x : ℝ} (hx : 0 ≤ x) :
    ContDiffAt ℝ ⊤ (enrichedBurgersPINN ε f θ) x := by
  rw [funext (enrichedBurgersPINN_def ε f θ)]
  have h1 : ContDiff ℝ ⊤ (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y) :=
    (contDiff_id.sub contDiff_const).mul (contDiff_twoLayerRaw θ)
  have hlift_cd : ContDiffAt ℝ ⊤ (burgersLifting 1 1) x :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt
  exact (h1.contDiffAt.add (contDiffAt_burgersScaledCorrector hε hc₀ θ hx)).sub hlift_cd

/-- Exact left Dirichlet boundary condition $\widetilde{u}(0;\theta) = -1$ whenever
$\varphi(0) \ne 0$. -/
@[grind =]
theorem enrichedBurgersPINN_zero {N₁ : ℕ} (ε : ℝ) {f : ℝ → ℝ}
    (hφ0 : burgersCorrector ε f 0 ≠ 0) (θ : TwoLayerParams N₁) :
    enrichedBurgersPINN ε f θ 0 = -1 := by
  rw [enrichedBurgersPINN_def, burgersScaledCorrector_def, burgersNormalizedCorrector_zero ε hφ0,
    burgersLifting_one_one]
  ring

/-- Right boundary trace $\widetilde{u}(1;\theta) = -1 + \widetilde{\varphi}^*(1)$, differing from
$-1$ only by an $O(e^{u^0(0)/\varepsilon})$ tail. -/
@[grind =]
theorem enrichedBurgersPINN_one {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ) (θ : TwoLayerParams N₁) :
    enrichedBurgersPINN ε f θ 1 = -1 + burgersScaledCorrector ε f θ 1 := by
  rw [enrichedBurgersPINN_def, burgersLifting_one_one]
  ring

/-- Closed-form AD-free first derivative of `enrichedBurgersPINN ε f θ` for $\varepsilon > 0$,
$u^0(0) < 0$, and $x \ge 0$:
$$\frac{d}{dx}\widetilde{u}(x;\theta) = \hat{u}(x;\theta) + (x - 1)\hat{u}_x(x;\theta) +
  \widetilde{\varphi}^*_x(x).$$ -/
theorem deriv_enrichedBurgersPINN {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) (θ : TwoLayerParams N₁) {x : ℝ} (hx : 0 ≤ x) :
    deriv (enrichedBurgersPINN ε f θ) x =
      twoLayerRaw θ x + (x - 1) * deriv (twoLayerRaw θ) x +
        deriv (burgersScaledCorrector ε f θ) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y)
      (1 * twoLayerRaw θ x + (x - 1) * deriv (twoLayerRaw θ) x) x :=
    ((hasDerivAt_id' x).sub_const 1).fun_mul
      (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x).hasDerivAt
  have hcor : HasDerivAt (burgersScaledCorrector ε f θ)
      (deriv (burgersScaledCorrector ε f θ) x) x :=
    ((contDiffAt_burgersScaledCorrector hε hc₀ θ hx).differentiableAt (by simp)).hasDerivAt
  have hlift : HasDerivAt (burgersLifting 1 1) 0 x := by
    have h1 : burgersLifting 1 1 = fun _ : ℝ ↦ (1 : ℝ) := funext burgersLifting_one_one
    rw [h1]
    exact hasDerivAt_const x (1 : ℝ)
  have htot : HasDerivAt (enrichedBurgersPINN ε f θ)
      ((1 * twoLayerRaw θ x + (x - 1) * deriv (twoLayerRaw θ) x) +
        deriv (burgersScaledCorrector ε f θ) x - 0) x := by
    rw [funext (enrichedBurgersPINN_def ε f θ)]
    exact (hlin.add hcor).sub hlift
  rw [htot.deriv]; ring

private lemma contDiffAt_deriv_of_contDiffAt_two {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) : ContDiffAt ℝ 1 (deriv g) x := by
  obtain ⟨u, hu_nhds, hu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hb : ContDiffOn ℝ 2 g (Metric.ball x r) := hu.mono hr_sub
  have hud : UniqueDiffOn ℝ (Metric.ball x r) := Metric.isOpen_ball.uniqueDiffOn
  have hd1 : ContDiffOn ℝ 1 (derivWithin g (Metric.ball x r)) (Metric.ball x r) :=
    ((contDiffOn_succ_iff_derivWithin hud).mp hb).2.2
  have hev : derivWithin g (Metric.ball x r) =ᶠ[nhds x] deriv g := by
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
    exact derivWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hy)
  exact (hd1.contDiffAt (Metric.ball_mem_nhds x hr_pos)).congr_of_eventuallyEq hev.symm

/-- Closed-form AD-free second derivative of `enrichedBurgersPINN ε f θ` for $\varepsilon > 0$,
$u^0(0) < 0$, and $x \ge 0$:
$$\frac{d^2}{dx^2}\widetilde{u}(x;\theta) = 2\hat{u}_x(x;\theta) + (x - 1)\hat{u}_{xx}(x;\theta) +
  \widetilde{\varphi}^*_{xx}(x).$$ -/
theorem iteratedDeriv_two_enrichedBurgersPINN {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) (θ : TwoLayerParams N₁) {x : ℝ} (hx : 0 ≤ x) :
    iteratedDeriv 2 (enrichedBurgersPINN ε f θ) x =
      2 * deriv (twoLayerRaw θ) x + (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
        iteratedDeriv 2 (burgersScaledCorrector ε f θ) x := by
  have hu : HasDerivAt (twoLayerRaw θ) (deriv (twoLayerRaw θ) x) x :=
    (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x).hasDerivAt
  have hraw_d1 : ContDiff ℝ 1 (deriv (twoLayerRaw θ)) :=
    (contDiff_succ_iff_deriv.mp ((contDiff_twoLayerRaw θ).of_le le_top)).2.2
  have hdu : HasDerivAt (deriv (twoLayerRaw θ)) (iteratedDeriv 2 (twoLayerRaw θ) x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hraw_d1.differentiable one_ne_zero x).hasDerivAt
  have hcor_d1 : HasDerivAt (burgersScaledCorrector ε f θ)
      (deriv (burgersScaledCorrector ε f θ) x) x :=
    ((contDiffAt_burgersScaledCorrector hε hc₀ θ hx).differentiableAt (by simp)).hasDerivAt
  have hcor_d2 : HasDerivAt (deriv (burgersScaledCorrector ε f θ))
      (iteratedDeriv 2 (burgersScaledCorrector ε f θ) x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hcor_cd2 : ContDiffAt ℝ 2 (burgersScaledCorrector ε f θ) x :=
      (contDiffAt_burgersScaledCorrector hε hc₀ θ hx).of_le le_top
    have hcor_ca1 : ContDiffAt ℝ 1 (deriv (burgersScaledCorrector ε f θ)) x :=
      contDiffAt_deriv_of_contDiffAt_two hcor_cd2
    exact (hcor_ca1.differentiableAt one_ne_zero).hasDerivAt
  have hprod : HasDerivAt (fun y : ℝ ↦ (y - 1) * deriv (twoLayerRaw θ) y)
      (1 * deriv (twoLayerRaw θ) x + (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x) x :=
    ((hasDerivAt_id' x).sub_const 1).fun_mul hdu
  have hsum : HasDerivAt
      (fun y : ℝ ↦ twoLayerRaw θ y + (y - 1) * deriv (twoLayerRaw θ) y +
        deriv (burgersScaledCorrector ε f θ) y)
      (deriv (twoLayerRaw θ) x +
        (1 * deriv (twoLayerRaw θ) x + (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x) +
        iteratedDeriv 2 (burgersScaledCorrector ε f θ) x) x :=
    (hu.add hprod).add hcor_d2
  have hd1_eq : deriv (enrichedBurgersPINN ε f θ) x =
      twoLayerRaw θ x + (x - 1) * deriv (twoLayerRaw θ) x +
        deriv (burgersScaledCorrector ε f θ) x :=
    deriv_enrichedBurgersPINN hε hc₀ θ hx
  have hd2_eq : deriv (deriv (enrichedBurgersPINN ε f θ)) x =
      deriv (fun y : ℝ ↦ twoLayerRaw θ y + (y - 1) * deriv (twoLayerRaw θ) y +
        deriv (burgersScaledCorrector ε f θ) y) x := by
    by_cases hx_pos : 0 < x
    · have hev : deriv (enrichedBurgersPINN ε f θ) =ᶠ[nhds x]
          fun y : ℝ ↦ twoLayerRaw θ y + (y - 1) * deriv (twoLayerRaw θ) y +
            deriv (burgersScaledCorrector ε f θ) y := by
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy
        exact deriv_enrichedBurgersPINN hε hc₀ θ hy.le
      exact hev.deriv_eq
    · have hx0 : x = 0 := le_antisymm (not_lt.mp hx_pos) hx
      subst hx0
      have hcd2 : ContDiffAt ℝ 2 (enrichedBurgersPINN ε f θ) 0 :=
        (contDiffAt_enrichedBurgersPINN hε hc₀ θ le_rfl).of_le le_top
      have hcd2_rhs : ContDiffAt ℝ 1
          (fun y : ℝ ↦ twoLayerRaw θ y + (y - 1) * deriv (twoLayerRaw θ) y +
            deriv (burgersScaledCorrector ε f θ) y) 0 := by
        have h1 : ContDiff ℝ 1 (fun y : ℝ ↦ twoLayerRaw θ y + (y - 1) * deriv (twoLayerRaw θ) y) :=
          ((contDiff_twoLayerRaw θ).of_le le_top).add
            ((contDiff_id.sub contDiff_const).mul hraw_d1)
        have h2 : ContDiffAt ℝ 1 (deriv (burgersScaledCorrector ε f θ)) 0 :=
          contDiffAt_deriv_of_contDiffAt_two
            ((contDiffAt_burgersScaledCorrector hε hc₀ θ le_rfl).of_le le_top)
        exact h1.contDiffAt.add h2
      have hdiff_l : DifferentiableAt ℝ (deriv (enrichedBurgersPINN ε f θ)) 0 :=
        (contDiffAt_deriv_of_contDiffAt_two hcd2).differentiableAt one_ne_zero
      have hdiff_r : DifferentiableAt ℝ
          (fun y : ℝ ↦ twoLayerRaw θ y + (y - 1) * deriv (twoLayerRaw θ) y +
            deriv (burgersScaledCorrector ε f θ) y) 0 :=
        hcd2_rhs.differentiableAt one_ne_zero
      have heq_pos : ∀ y > (0 : ℝ), deriv (enrichedBurgersPINN ε f θ) y =
          twoLayerRaw θ y + (y - 1) * deriv (twoLayerRaw θ) y +
            deriv (burgersScaledCorrector ε f θ) y :=
        fun y hy ↦ deriv_enrichedBurgersPINN hε hc₀ θ hy.le
      have hseq : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hseq_ne : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) Filter.atTop
          (nhdsWithin 0 {0}ᶜ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Filter.Eventually.of_forall fun n ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
            positivity)
      let h1_lim := hdiff_l.hasDerivAt.tendsto_slope_zero.comp hseq_ne
      let h2_lim := hdiff_r.hasDerivAt.tendsto_slope_zero.comp hseq_ne
      have hcongr_seq :
          ((fun t : ℝ ↦ t⁻¹ • (deriv (enrichedBurgersPINN ε f θ) (0 + t) -
            deriv (enrichedBurgersPINN ε f θ) 0)) ∘ fun n : ℕ ↦ (1 : ℝ) / (n + 1)) =
          ((fun t : ℝ ↦ t⁻¹ • ((twoLayerRaw θ (0 + t) +
              (0 + t - 1) * deriv (twoLayerRaw θ) (0 + t) +
              deriv (burgersScaledCorrector ε f θ) (0 + t)) -
            (twoLayerRaw θ 0 + (0 - 1) * deriv (twoLayerRaw θ) 0 +
              deriv (burgersScaledCorrector ε f θ) 0))) ∘ fun n : ℕ ↦ (1 : ℝ) / (n + 1)) := by
        ext n
        simp only [Function.comp_apply, zero_add]
        rw [heq_pos ((1 : ℝ) / (n + 1)) (by positivity), hd1_eq]
      have h1_lim' : Filter.Tendsto
          ((fun t : ℝ ↦ t⁻¹ • ((twoLayerRaw θ (0 + t) +
              (0 + t - 1) * deriv (twoLayerRaw θ) (0 + t) +
              deriv (burgersScaledCorrector ε f θ) (0 + t)) -
            (twoLayerRaw θ 0 + (0 - 1) * deriv (twoLayerRaw θ) 0 +
              deriv (burgersScaledCorrector ε f θ) 0))) ∘ fun n : ℕ ↦ (1 : ℝ) / (n + 1))
          Filter.atTop (nhds (deriv (deriv (enrichedBurgersPINN ε f θ)) 0)) := by
        rw [← hcongr_seq]
        exact h1_lim
      exact tendsto_nhds_unique h1_lim' h2_lim
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd2_eq, hsum.deriv]; ring

/-- **Exact Singular-Cancellation Residual Identity for `enrichedBurgersPINN`**: for
$\varepsilon > 0$, $u^0(0) < 0$, and $x \ge 0$, substituting
$-\varepsilon \widetilde{\varphi}^*_{xx} = -(u^0(0) + \varphi)\widetilde{\varphi}^*_x$ gives
$$\begin{aligned}
  -\varepsilon \widetilde{u}_{xx} + \widetilde{u}\widetilde{u}_x - f
  &= -2\varepsilon\hat{u}_x - \varepsilon(x-1)\hat{u}_{xx}
     + \bigl((x-1)\hat{u}\bigr)_x\bigl((x-1)\hat{u} + \widetilde{\varphi}^* - g\bigr) \\
  &\quad + \bigl(\widetilde{u} - (u^0(0) + \varphi)\bigr)\widetilde{\varphi}^*_x - f.
\end{aligned}$$ -/
theorem burgersOp_enrichedBurgersPINN_sub {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) (θ : TwoLayerParams N₁) {x : ℝ} (hx : 0 ≤ x) :
    burgersOp ε (enrichedBurgersPINN ε f θ) x - f x =
      -2 * ε * deriv (twoLayerRaw θ) x -
        ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
        deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
          ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x) +
        (enrichedBurgersPINN ε f θ x - (burgersLimitSol f 0 + burgersCorrector ε f x)) *
          deriv (burgersScaledCorrector ε f θ) x - f x := by
  have hv_deriv : deriv (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y) x =
      twoLayerRaw θ x + (x - 1) * deriv (twoLayerRaw θ) x := by
    have h := (((hasDerivAt_id' x).sub_const 1).fun_mul
      (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x).hasDerivAt).deriv
    linarith
  have hode := burgersScaledCorrector_secondOrder_ode hε hc₀ θ hx
  rw [burgersOp_apply, deriv_enrichedBurgersPINN hε hc₀ θ hx,
    iteratedDeriv_two_enrichedBurgersPINN hε hc₀ θ hx, hv_deriv]
  dsimp only [enrichedBurgersPINN]
  linear_combination hode

/-- Right-hand side printed in Equation `(3.26)` of the source preprint
for the Burgers PDE residual. -/
noncomputable def burgersPaperLossRHS {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ)
    (θ : TwoLayerParams N₁) (x : ℝ) : ℝ :=
  -2 * ε * deriv (twoLayerRaw θ) x -
    ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
    deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
      ((x - 1) * twoLayerRaw θ x - burgersScaledCorrector ε f θ x - burgersLifting 1 1 x) +
    (burgersLimitSol f x - burgersLimitSol f 0) * deriv (burgersScaledCorrector ε f θ) x

/-- **Counterexample for Equation `(3.26)`**: on the benchmark $f \equiv -1$,
$\varepsilon = 10^{-4} > 0$, zero-weight two-layer network $\theta = (0, 0, 0) :
\mathrm{TwoLayerParams}\;1$, and interior point $x = 1/2 \in (0, 1)$, the true Burgers residual
$-\varepsilon\widetilde{u}_{xx} + \widetilde{u}\widetilde{u}_x - f$ equals $1$ while the formula
printed in `(3.26)` equals $0$. -/
theorem not_burgers_paper_loss_formula :
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 4
    let f : ℝ → ℝ := fun _ ↦ -1
    let θ : TwoLayerParams 1 := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
    let x : ℝ := 1 / 2
    0 < ε ∧ x ∈ Set.Ioo (0 : ℝ) 1 ∧
      burgersOp ε (enrichedBurgersPINN ε f θ) x - f x ≠ burgersPaperLossRHS ε f θ x := by
  let ε : ℝ := (10 : ℝ)⁻¹ ^ 4
  let f : ℝ → ℝ := fun _ ↦ -1
  let θ : TwoLayerParams 1 := ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  let x : ℝ := 1 / 2
  have hε : 0 < ε := by positivity
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [x]
  have hraw : twoLayerRaw θ = fun _ ↦ 0 := by ext y; rw [twoLayerRaw_def]; simp [θ]
  have hcor : burgersScaledCorrector ε f θ = fun _ ↦ 0 := by
    ext y; rw [burgersScaledCorrector_def, burgersNormalizedCorrector_def, hraw]; simp
  have hu : enrichedBurgersPINN ε f θ = fun _ ↦ -1 := by
    ext y; rw [enrichedBurgersPINN_def, hraw, hcor, burgersLifting_one_one]; ring
  refine ⟨hε, hx, ?_⟩
  have hlhs : burgersOp ε (enrichedBurgersPINN ε f θ) x - f x = 1 := by
    rw [burgersOp_apply, hu, iteratedDeriv_succ, iteratedDeriv_one]
    simp [f]
  have hrhs : burgersPaperLossRHS ε f θ x = 0 := by
    dsimp only [burgersPaperLossRHS]
    rw [hraw, hcor, iteratedDeriv_succ, iteratedDeriv_one]
    simp
  rw [hlhs, hrhs]
  norm_num

/-- Repaired asymptotic Burgers residual obtained by replacing $\widetilde{u} - (u^0(0) + \varphi)$
in `burgersOp_enrichedBurgersPINN_sub` with $u^0(x) - u^0(0)$ while retaining the
$+ \widetilde{\varphi}^*$ sign and $-f(x)$ source term. -/
noncomputable def burgersRepairedAsymptoticResidual {N₁ : ℕ} (ε : ℝ) (f : ℝ → ℝ)
    (θ : TwoLayerParams N₁) (x : ℝ) : ℝ :=
  -2 * ε * deriv (twoLayerRaw θ) x -
    ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
    deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
      ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x) +
    (burgersLimitSol f x - burgersLimitSol f 0) * deriv (burgersScaledCorrector ε f θ) x - f x

/-- Interior collocation loss $\mathcal{L}(\theta, \mathcal{T})$ of `enrichedBurgersPINN ε f θ` on
a finite interior sample `pts`. -/
noncomputable def enrichedBurgersLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) : ℝ :=
  NeuralNetwork.physicsLoss (burgersOp ε) f pts (enrichedBurgersPINN ε f θ)

/-- Definitional unfolding of `enrichedBurgersLoss`. -/
lemma enrichedBurgersLoss_def {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    enrichedBurgersLoss ε f pts θ =
      NeuralNetwork.physicsLoss (burgersOp ε) f pts (enrichedBurgersPINN ε f θ) := rfl

/-- `enrichedBurgersLoss` is always nonnegative. -/
theorem enrichedBurgersLoss_nonneg {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    0 ≤ enrichedBurgersLoss ε f pts θ :=
  NeuralNetwork.physicsLoss_nonneg (burgersOp ε) f pts (enrichedBurgersPINN ε f θ)

/-- On a nonempty finite collocation set, `enrichedBurgersLoss` vanishes if and only if the Burgers
PDE residual vanishes at every collocation point. -/
theorem enrichedBurgersLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    enrichedBurgersLoss ε f pts θ = 0 ↔
      ∀ i, burgersOp ε (enrichedBurgersPINN ε f θ) (pts i) = f (pts i) :=
  NeuralNetwork.physicsLoss_eq_zero_iff (burgersOp ε) f pts (enrichedBurgersPINN ε f θ)

private lemma abs_deriv_burgersScaledCorrector_le {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hc₀ : burgersLimitSol f 0 < 0) (hc₀_ne : burgersLimitSol f 0 ≠ -1)
    (θ : TwoLayerParams N₁) {x : ℝ} (hx : 0 ≤ x) :
    let c₀ := burgersLimitSol f 0
    let Cφ := |2 * c₀ * (1 + c₀)| / min (1 - c₀) (-2 * c₀)
    let C'φ := |c₀| * Cφ + (1 / 2 : ℝ) * Cφ ^ 2
    |deriv (burgersScaledCorrector ε f θ) x| ≤
      ((|twoLayerRaw θ 0| / |-1 - c₀|) * C'φ / ε) * Real.exp (c₀ * x / ε) := by
  intro c₀ Cφ C'φ
  have hφ0_eq : burgersCorrector ε f 0 = -1 - c₀ := burgersCorrector_zero ε hc₀.ne
  have hφ0_ne : burgersCorrector ε f 0 ≠ 0 := burgersCorrector_zero_ne_zero ε hc₀.ne hc₀_ne
  have hfun : burgersScaledCorrector ε f θ =
      fun y ↦ (twoLayerRaw θ 0 / burgersCorrector ε f 0) * burgersCorrector ε f y := by
    ext y; rw [burgersScaledCorrector_def, burgersNormalizedCorrector_def]; ring
  rw [hfun, deriv_const_mul_field, abs_mul, abs_div, hφ0_eq]
  have hd := abs_deriv_burgersCorrector_le hε hc₀ hx
  dsimp only [c₀, Cφ, C'φ] at hd ⊢
  calc
    |twoLayerRaw θ 0| / |-1 - burgersLimitSol f 0| * |deriv (burgersCorrector ε f) x|
        ≤ |twoLayerRaw θ 0| / |-1 - burgersLimitSol f 0| *
          (((|burgersLimitSol f 0| *
              (|2 * burgersLimitSol f 0 * (1 + burgersLimitSol f 0)| /
                min (1 - burgersLimitSol f 0) (-2 * burgersLimitSol f 0)) +
            1 / 2 *
              (|2 * burgersLimitSol f 0 * (1 + burgersLimitSol f 0)| /
                min (1 - burgersLimitSol f 0) (-2 * burgersLimitSol f 0)) ^ 2) / ε) *
            Real.exp (burgersLimitSol f 0 * x / ε)) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
    _ = (|twoLayerRaw θ 0| / |-1 - burgersLimitSol f 0|) *
          (|burgersLimitSol f 0| *
            (|2 * burgersLimitSol f 0 * (1 + burgersLimitSol f 0)| /
              min (1 - burgersLimitSol f 0) (-2 * burgersLimitSol f 0)) +
          1 / 2 *
            (|2 * burgersLimitSol f 0 * (1 + burgersLimitSol f 0)| /
              min (1 - burgersLimitSol f 0) (-2 * burgersLimitSol f 0)) ^ 2) / ε *
          Real.exp (burgersLimitSol f 0 * x / ε) := by ring

/-- **$\varepsilon$-Uniform Boundedness of the Repaired Asymptotic Burgers Residual**: for every
$f \in C^1([0, 1])$ satisfying $\int_1^x f(s)\,ds > -1/2$ on $[0, 1]$ with $u^0(0) \ne -1$ and
every $\theta : \mathrm{TwoLayerParams}\;N_1$, `burgersRepairedAsymptoticResidual ε f θ x` is
uniformly bounded across all $(\varepsilon, x) \in (0, 1] \times [0, 1]$. -/
theorem exists_uniform_bound_burgers_repaired_residual {N₁ : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s)
    (hc₀_ne : burgersLimitSol f 0 ≠ -1) (θ : TwoLayerParams N₁) :
    ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |burgersRepairedAsymptoticResidual ε f θ x| ≤ M := by
  let u₀ := burgersLimitSol f
  let c₀ := u₀ 0
  have hc₀ : c₀ < 0 := burgersLimitSol_neg hf_int ⟨le_rfl, zero_le_one⟩
  have hφ0_eq : burgersCorrector 1 f 0 = -1 - c₀ := burgersCorrector_zero 1 hc₀.ne
  have hφ0_ne : |-1 - c₀| ≠ 0 := abs_ne_zero.mpr (by intro h; apply hc₀_ne; linarith)
  let d₁u₀ : ℝ → ℝ := fun x ↦ f x / u₀ x
  have hu₀_cd1 : ContDiffOn ℝ 1 u₀ (Set.Icc 0 1) :=
    contDiffOn_one_burgersLimitSol hf.continuousOn hf_int
  have hd₁u₀_cont : ContinuousOn d₁u₀ (Set.Icc 0 1) :=
    hf.continuousOn.div hu₀_cd1.continuousOn fun _ hx ↦ (burgersLimitSol_neg hf_int hx).ne
  obtain ⟨L₀', hL₀'⟩ := isCompact_Icc.exists_bound_of_continuousOn hd₁u₀_cont
  let L₀ : ℝ := max L₀' 0
  have hL₀_nn : 0 ≤ L₀ := le_max_right _ _
  have hd_eq_on : Set.EqOn (derivWithin u₀ (Set.Icc 0 1)) d₁u₀ (Set.Icc 0 1) :=
    Set.EqOn.of_subset_closure
      (fun s hs ↦ by
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
        have hode := burgersLimitSol_inviscid_ode hf.continuousOn hf_int hs
        have hu₀_ne := (burgersLimitSol_neg hf_int (Set.Ioo_subset_Icc_self hs)).ne
        dsimp [d₁u₀]
        rw [eq_div_iff hu₀_ne, mul_comm]
        exact hode)
      (hu₀_cd1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
      hd₁u₀_cont
      Set.Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
  have hu₀_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u₀ x - c₀| ≤ L₀ * x := fun x hx ↦ by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := u₀) (f' := d₁u₀) (C := L₀)
      (fun s hs ↦ ((hu₀_cd1.differentiableOn one_ne_zero s hs).hasDerivWithinAt).congr_deriv
        (hd_eq_on hs))
      (fun s hs ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |d₁u₀ s| ≤ L₀' := by simpa [Real.norm_eq_abs] using hL₀' s hs
        exact h1.trans (le_max_left _ _))
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hx
    simpa [Real.norm_eq_abs, c₀, abs_of_nonneg hx.1] using hmv
  obtain ⟨B₀, hB₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (contDiff_twoLayerRaw θ).continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_twoLayerRaw θ).continuous_deriv le_top).continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_twoLayerRaw θ).continuous_iteratedDeriv 2 le_top).continuousOn
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let M₀ : ℝ := max B₀ 0; let M₁ : ℝ := max B₁ 0
  let M₂ : ℝ := max B₂ 0; let Mf : ℝ := max Bf 0
  let Cφ : ℝ := |2 * c₀ * (1 + c₀)| / min (1 - c₀) (-2 * c₀)
  have hCφ_nn : 0 ≤ Cφ := div_nonneg (abs_nonneg _) (lt_min (by linarith) (by linarith)).le
  let C'φ : ℝ := |c₀| * Cφ + (1 / 2 : ℝ) * Cφ ^ 2
  let Csc : ℝ := (|twoLayerRaw θ 0| / |-1 - c₀|) * Cφ
  let C'sc : ℝ := (|twoLayerRaw θ 0| / |-1 - c₀|) * C'φ
  let M : ℝ := 2 * M₁ + M₂ + (M₀ + M₁) * (M₀ + Csc + 1) +
    L₀ * C'sc * (1 / ((-c₀) * Real.exp 1)) + Mf
  have hM_nn : 0 ≤ M := by
    have hM₀ : 0 ≤ M₀ := le_max_right _ _
    have hM₁ : 0 ≤ M₁ := le_max_right _ _
    have hM₂ : 0 ≤ M₂ := le_max_right _ _
    have hMf : 0 ≤ Mf := le_max_right _ _
    have hCsc : 0 ≤ Csc := by dsimp only [Csc]; positivity
    have hC'sc : 0 ≤ C'sc := by dsimp only [C'sc, C'φ]; positivity
    have hexp : 0 ≤ 1 / ((-c₀) * Real.exp 1) :=
      div_nonneg zero_le_one (mul_nonneg (neg_nonneg.mpr hc₀.le) (Real.exp_pos 1).le)
    dsimp only [M]; positivity
  refine ⟨M, hM_nn, fun ε hε x hx ↦ ?_⟩
  have hu0' : |twoLayerRaw θ x| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ x hx
  have hu0 : |twoLayerRaw θ x| ≤ M₀ := hu0'.trans (le_max_left _ _)
  have hu1' : |deriv (twoLayerRaw θ) x| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ x hx
  have hu1 : |deriv (twoLayerRaw θ) x| ≤ M₁ := hu1'.trans (le_max_left _ _)
  have hu2' : |iteratedDeriv 2 (twoLayerRaw θ) x| ≤ B₂ := by
    simpa [Real.norm_eq_abs] using hB₂ x hx
  have hu2 : |iteratedDeriv 2 (twoLayerRaw θ) x| ≤ M₂ := hu2'.trans (le_max_left _ _)
  have hfx' : |f x| ≤ Bf := by simpa [Real.norm_eq_abs] using hBf x hx
  have hfx : |f x| ≤ Mf := hfx'.trans (le_max_left _ _)
  have hxm1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hE_le : Real.exp (c₀ * x / ε) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc₀.le hx.1) hε.1.le)
  have hsc_le : |burgersScaledCorrector ε f θ x| ≤ Csc := by
    rw [burgersScaledCorrector_def, burgersNormalizedCorrector_def,
      burgersCorrector_zero ε hc₀.ne, abs_mul, abs_div]
    have hφ_le := (abs_burgersCorrector_le hε.1 hc₀ hx.1).trans
      (mul_le_of_le_one_right hCφ_nn hE_le)
    calc
      |burgersCorrector ε f x| / |-1 - c₀| * |twoLayerRaw θ 0|
          ≤ Cφ / |-1 - c₀| * |twoLayerRaw θ 0| := by gcongr
      _ = Csc := by dsimp [Csc]; ring
  have hv_der : |deriv (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y) x| ≤ M₀ + M₁ := by
    have heq : deriv (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y) x =
        twoLayerRaw θ x + (x - 1) * deriv (twoLayerRaw θ) x := by
      have h := (((hasDerivAt_id' x).sub_const 1).fun_mul
        (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x).hasDerivAt).deriv
      simpa [Pi.mul_apply] using h
    rw [heq]
    have h1 := abs_add_le (twoLayerRaw θ x) ((x - 1) * deriv (twoLayerRaw θ) x)
    rw [abs_mul] at h1
    have h2 : |x - 1| * |deriv (twoLayerRaw θ) x| ≤ M₁ :=
      (mul_le_of_le_one_left (abs_nonneg _) hxm1).trans hu1
    linarith
  have hv_val : |(x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x -
      burgersLifting 1 1 x| ≤ M₀ + Csc + 1 := by
    rw [burgersLifting_one_one]
    have h1 := abs_sub ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x) 1
    have h2 := abs_add_le ((x - 1) * twoLayerRaw θ x) (burgersScaledCorrector ε f θ x)
    rw [abs_one] at h1
    rw [abs_mul] at h2
    have h3 : |x - 1| * |twoLayerRaw θ x| ≤ M₀ :=
      (mul_le_of_le_one_left (abs_nonneg _) hxm1).trans hu0
    linarith
  have hasymp : |(burgersLimitSol f x - burgersLimitSol f 0) *
      deriv (burgersScaledCorrector ε f θ) x| ≤
      L₀ * C'sc * (1 / ((-c₀) * Real.exp 1)) := by
    rw [abs_mul]
    have hdsc := abs_deriv_burgersScaledCorrector_le hε.1 hc₀ hc₀_ne θ hx.1
    dsimp only [c₀, Cφ, C'φ, C'sc] at hdsc ⊢
    have h1 := mul_le_mul (hu₀_lip x hx) hdsc (abs_nonneg _) (mul_nonneg hL₀_nn hx.1)
    have h2 : L₀ * x * ((|twoLayerRaw θ 0| / |-1 - u₀ 0| * C'φ / ε) *
        Real.exp (u₀ 0 * x / ε)) =
        L₀ * C'sc * (x * (1 / ε) * Real.exp (u₀ 0 * x / ε)) := by
      dsimp only [C'sc, u₀]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_inv_eps_exp_le hc₀ hε.1) (by positivity))
  dsimp only [burgersRepairedAsymptoticResidual]
  have ht1 : |-2 * ε * deriv (twoLayerRaw θ) x| ≤ 2 * M₁ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε.1]
    have hε0 : 0 ≤ ε := hε.1.le
    have hε1 : ε ≤ 1 := hε.2
    calc
      2 * ε * |deriv (twoLayerRaw θ) x| ≤ 2 * 1 * M₁ := by gcongr
      _ = 2 * M₁ := by ring
  have ht2 : |ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x| ≤ M₂ := by
    rw [abs_mul, abs_mul, abs_of_pos hε.1]
    have hε0 : 0 ≤ ε := hε.1.le
    have hε1 : ε ≤ 1 := hε.2
    calc
      ε * |x - 1| * |iteratedDeriv 2 (twoLayerRaw θ) x| ≤ 1 * 1 * M₂ := by gcongr
      _ = M₂ := by ring
  have ht3 : |deriv (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y) x *
      ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x)| ≤
      (M₀ + M₁) * (M₀ + Csc + 1) := by
    rw [abs_mul]
    exact mul_le_mul hv_der hv_val (abs_nonneg _) (by positivity)
  calc
    |-2 * ε * deriv (twoLayerRaw θ) x - ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
      deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
        ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x) +
      (burgersLimitSol f x - burgersLimitSol f 0) * deriv (burgersScaledCorrector ε f θ) x -
      f x|
      ≤ |-2 * ε * deriv (twoLayerRaw θ) x - ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
          deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
            ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x) +
          (burgersLimitSol f x - burgersLimitSol f 0) * deriv (burgersScaledCorrector ε f θ) x| +
        |f x| := abs_sub _ _
    _ ≤ |-2 * ε * deriv (twoLayerRaw θ) x - ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
          deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
            ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x)| +
        |(burgersLimitSol f x - burgersLimitSol f 0) * deriv (burgersScaledCorrector ε f θ) x| +
        |f x| := add_le_add_left (abs_add_le _ _) _
    _ ≤ |-2 * ε * deriv (twoLayerRaw θ) x - ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x| +
        |deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
          ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x)| +
        |(burgersLimitSol f x - burgersLimitSol f 0) * deriv (burgersScaledCorrector ε f θ) x| +
        |f x| := add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
    _ ≤ |-2 * ε * deriv (twoLayerRaw θ) x| + |ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x| +
        |deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
          ((x - 1) * twoLayerRaw θ x + burgersScaledCorrector ε f θ x - burgersLifting 1 1 x)| +
        |(burgersLimitSol f x - burgersLimitSol f 0) * deriv (burgersScaledCorrector ε f θ) x| +
        |f x| := add_le_add_left (add_le_add_left (add_le_add_left (abs_sub _ _) _) _) _
    _ ≤ 2 * M₁ + M₂ + (M₀ + M₁) * (M₀ + Csc + 1) +
        L₀ * C'sc * (1 / ((-c₀) * Real.exp 1)) + Mf := by
      gcongr

/-- **$\varepsilon$-Uniform Boundedness of the Compatible Exact Burgers PDE Residual**: when the
network boundary value matches the corrector amplitude
$\hat{u}(0;\theta) = \varphi(0) = -1 - u^0(0)$, the exact Burgers PDE residual
`burgersOp ε (enrichedBurgersPINN ε f θ) x - f x` is uniformly bounded across all
$(\varepsilon, x) \in (0, 1] \times [0, 1]$. -/
theorem exists_uniform_bound_burgers_exact_residual {N₁ : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s)
    (hc₀_ne : burgersLimitSol f 0 ≠ -1) (θ : TwoLayerParams N₁)
    (hcompat : twoLayerRaw θ 0 = -1 - burgersLimitSol f 0) :
    ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |burgersOp ε (enrichedBurgersPINN ε f θ) x - f x| ≤ M := by
  let u₀ := burgersLimitSol f
  let c₀ := u₀ 0
  have hc₀ : c₀ < 0 := burgersLimitSol_neg hf_int ⟨le_rfl, zero_le_one⟩
  obtain ⟨B₀, hB₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (contDiff_twoLayerRaw θ).continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_twoLayerRaw θ).continuous_deriv le_top).continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_twoLayerRaw θ).continuous_iteratedDeriv 2 le_top).continuousOn
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  let M₀ : ℝ := max B₀ 0; let M₁ : ℝ := max B₁ 0
  let M₂ : ℝ := max B₂ 0; let Mf : ℝ := max Bf 0
  let Cφ : ℝ := |2 * c₀ * (1 + c₀)| / min (1 - c₀) (-2 * c₀)
  have hCφ_nn : 0 ≤ Cφ := div_nonneg (abs_nonneg _) (lt_min (by linarith) (by linarith)).le
  let C'φ : ℝ := |c₀| * Cφ + (1 / 2 : ℝ) * Cφ ^ 2
  let M : ℝ := 2 * M₁ + M₂ + (M₀ + M₁) * (M₀ + Cφ + 1) +
    (M₀ + M₁) * C'φ * (1 / ((-c₀) * Real.exp 1)) + Mf
  have hM_nn : 0 ≤ M := by
    have hM₀ : 0 ≤ M₀ := le_max_right _ _
    have hM₁ : 0 ≤ M₁ := le_max_right _ _
    have hM₂ : 0 ≤ M₂ := le_max_right _ _
    have hMf : 0 ≤ Mf := le_max_right _ _
    have hC'φ : 0 ≤ C'φ := by dsimp only [C'φ]; positivity
    have hexp : 0 ≤ 1 / ((-c₀) * Real.exp 1) :=
      div_nonneg zero_le_one (mul_nonneg (neg_nonneg.mpr hc₀.le) (Real.exp_pos 1).le)
    dsimp only [M]; positivity
  refine ⟨M, hM_nn, fun ε hε x hx ↦ ?_⟩
  have hφ0_eq : burgersCorrector ε f 0 = -1 - c₀ := burgersCorrector_zero ε hc₀.ne
  have hφ0_ne : burgersCorrector ε f 0 ≠ 0 := burgersCorrector_zero_ne_zero ε hc₀.ne hc₀_ne
  have hsc_eq_φ : burgersScaledCorrector ε f θ = burgersCorrector ε f := by
    ext y
    rw [burgersScaledCorrector_def, burgersNormalizedCorrector_def, hcompat, ← hφ0_eq,
      div_mul_cancel₀ _ hφ0_ne]
  have hu0' : |twoLayerRaw θ x| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ x hx
  have hu0 : |twoLayerRaw θ x| ≤ M₀ := hu0'.trans (le_max_left _ _)
  have hu1' : |deriv (twoLayerRaw θ) x| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ x hx
  have hu1 : |deriv (twoLayerRaw θ) x| ≤ M₁ := hu1'.trans (le_max_left _ _)
  have hu2' : |iteratedDeriv 2 (twoLayerRaw θ) x| ≤ B₂ := by
    simpa [Real.norm_eq_abs] using hB₂ x hx
  have hu2 : |iteratedDeriv 2 (twoLayerRaw θ) x| ≤ M₂ := hu2'.trans (le_max_left _ _)
  have hfx' : |f x| ≤ Bf := by simpa [Real.norm_eq_abs] using hBf x hx
  have hfx : |f x| ≤ Mf := hfx'.trans (le_max_left _ _)
  have hxm1 : |x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hE_le : Real.exp (c₀ * x / ε) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc₀.le hx.1) hε.1.le)
  have hφ_le : |burgersCorrector ε f x| ≤ Cφ :=
    (abs_burgersCorrector_le hε.1 hc₀ hx.1).trans (mul_le_of_le_one_right hCφ_nn hE_le)
  let g : ℝ → ℝ := fun y ↦ (y - 1) * twoLayerRaw θ y - 1 - c₀
  have hg0 : g 0 = 0 := by dsimp only [g]; rw [hcompat]; ring
  have hg_lip : |g x| ≤ (M₀ + M₁) * x := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun y ↦ twoLayerRaw θ y + (y - 1) * deriv (twoLayerRaw θ) y)
      (C := M₀ + M₁)
      (fun y _ ↦ by
        have h := (((hasDerivAt_id' y).sub_const 1).fun_mul
          (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one y).hasDerivAt).sub_const
          (1 + c₀)
        have hg_eq : g = fun z ↦ (z - 1) * twoLayerRaw θ z - (1 + c₀) := by
          ext z; dsimp [g]; ring
        rw [hg_eq]
        convert h.hasDerivWithinAt using 1
        ring)
      (fun y hy ↦ by
        rw [Real.norm_eq_abs]
        have hy0' : |twoLayerRaw θ y| ≤ B₀ := by simpa [Real.norm_eq_abs] using hB₀ y hy
        have hy0 : |twoLayerRaw θ y| ≤ M₀ := hy0'.trans (le_max_left _ _)
        have hy1' : |deriv (twoLayerRaw θ) y| ≤ B₁ := by simpa [Real.norm_eq_abs] using hB₁ y hy
        have hy1 : |deriv (twoLayerRaw θ) y| ≤ M₁ := hy1'.trans (le_max_left _ _)
        have hym1 : |y - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have htri := abs_add_le (twoLayerRaw θ y) ((y - 1) * deriv (twoLayerRaw θ) y)
        rw [abs_mul] at htri
        have hmul : |y - 1| * |deriv (twoLayerRaw θ) y| ≤ M₁ :=
          (mul_le_of_le_one_left (abs_nonneg _) hym1).trans hy1
        linarith)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hx
    simpa [Real.norm_eq_abs, hg0, abs_of_nonneg hx.1] using hmv
  have hdiff_eq : enrichedBurgersPINN ε f θ x - (burgersLimitSol f 0 + burgersCorrector ε f x) =
      g x := by
    rw [enrichedBurgersPINN_def, hsc_eq_φ, burgersLifting_one_one]
    dsimp [g, c₀, u₀]; ring
  rw [burgersOp_enrichedBurgersPINN_sub hε.1 hc₀ θ hx.1, hsc_eq_φ, hdiff_eq]
  have hv_der : |deriv (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y) x| ≤ M₀ + M₁ := by
    have heq : deriv (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y) x =
        twoLayerRaw θ x + (x - 1) * deriv (twoLayerRaw θ) x := by
      have h := (((hasDerivAt_id' x).sub_const 1).fun_mul
        (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x).hasDerivAt).deriv
      simpa [Pi.mul_apply] using h
    rw [heq]
    have h1 := abs_add_le (twoLayerRaw θ x) ((x - 1) * deriv (twoLayerRaw θ) x)
    rw [abs_mul] at h1
    have h2 : |x - 1| * |deriv (twoLayerRaw θ) x| ≤ M₁ :=
      (mul_le_of_le_one_left (abs_nonneg _) hxm1).trans hu1
    linarith
  have hv_val : |(x - 1) * twoLayerRaw θ x + burgersCorrector ε f x -
      burgersLifting 1 1 x| ≤ M₀ + Cφ + 1 := by
    rw [burgersLifting_one_one]
    have h1 := abs_sub ((x - 1) * twoLayerRaw θ x + burgersCorrector ε f x) 1
    have h2 := abs_add_le ((x - 1) * twoLayerRaw θ x) (burgersCorrector ε f x)
    rw [abs_one] at h1
    rw [abs_mul] at h2
    have h3 : |x - 1| * |twoLayerRaw θ x| ≤ M₀ :=
      (mul_le_of_le_one_left (abs_nonneg _) hxm1).trans hu0
    linarith
  have hrem_bd : |g x * deriv (burgersCorrector ε f) x| ≤
      (M₀ + M₁) * C'φ * (1 / ((-c₀) * Real.exp 1)) := by
    rw [abs_mul]
    have hdφ := abs_deriv_burgersCorrector_le hε.1 hc₀ hx.1
    dsimp only [c₀, Cφ, C'φ] at hdφ ⊢
    have h1 := mul_le_mul hg_lip hdφ (abs_nonneg _) (mul_nonneg (by positivity) hx.1)
    have h2 : (M₀ + M₁) * x * ((C'φ / ε) * Real.exp (u₀ 0 * x / ε)) =
        (M₀ + M₁) * C'φ * (x * (1 / ε) * Real.exp (u₀ 0 * x / ε)) := by
      dsimp [C'φ, u₀]; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_inv_eps_exp_le hc₀ hε.1) (by positivity))
  have ht1 : |-2 * ε * deriv (twoLayerRaw θ) x| ≤ 2 * M₁ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hε.1]
    have hε0 : 0 ≤ ε := hε.1.le
    have hε1 : ε ≤ 1 := hε.2
    calc
      2 * ε * |deriv (twoLayerRaw θ) x| ≤ 2 * 1 * M₁ := by gcongr
      _ = 2 * M₁ := by ring
  have ht2 : |ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x| ≤ M₂ := by
    rw [abs_mul, abs_mul, abs_of_pos hε.1]
    have hε0 : 0 ≤ ε := hε.1.le
    have hε1 : ε ≤ 1 := hε.2
    calc
      ε * |x - 1| * |iteratedDeriv 2 (twoLayerRaw θ) x| ≤ 1 * 1 * M₂ := by gcongr
      _ = M₂ := by ring
  have ht3 : |deriv (fun y : ℝ ↦ (y - 1) * twoLayerRaw θ y) x *
      ((x - 1) * twoLayerRaw θ x + burgersCorrector ε f x - burgersLifting 1 1 x)| ≤
      (M₀ + M₁) * (M₀ + Cφ + 1) := by
    rw [abs_mul]
    exact mul_le_mul hv_der hv_val (abs_nonneg _) (by positivity)
  calc
    |-2 * ε * deriv (twoLayerRaw θ) x - ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
      deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
        ((x - 1) * twoLayerRaw θ x + burgersCorrector ε f x - burgersLifting 1 1 x) +
      g x * deriv (burgersCorrector ε f) x - f x|
      ≤ |-2 * ε * deriv (twoLayerRaw θ) x - ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
          deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
            ((x - 1) * twoLayerRaw θ x + burgersCorrector ε f x - burgersLifting 1 1 x) +
          g x * deriv (burgersCorrector ε f) x| + |f x| := abs_sub _ _
    _ ≤ |-2 * ε * deriv (twoLayerRaw θ) x - ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x +
          deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
            ((x - 1) * twoLayerRaw θ x + burgersCorrector ε f x - burgersLifting 1 1 x)| +
        |g x * deriv (burgersCorrector ε f) x| + |f x| := add_le_add_left (abs_add_le _ _) _
    _ ≤ |-2 * ε * deriv (twoLayerRaw θ) x - ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x| +
        |deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
          ((x - 1) * twoLayerRaw θ x + burgersCorrector ε f x - burgersLifting 1 1 x)| +
        |g x * deriv (burgersCorrector ε f) x| + |f x| :=
      add_le_add_left (add_le_add_left (abs_add_le _ _) _) _
    _ ≤ |-2 * ε * deriv (twoLayerRaw θ) x| + |ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x| +
        |deriv (fun y ↦ (y - 1) * twoLayerRaw θ y) x *
          ((x - 1) * twoLayerRaw θ x + burgersCorrector ε f x - burgersLifting 1 1 x)| +
        |g x * deriv (burgersCorrector ε f) x| + |f x| :=
      add_le_add_left (add_le_add_left (add_le_add_left (abs_sub _ _) _) _) _
    _ ≤ 2 * M₁ + M₂ + (M₀ + M₁) * (M₀ + Cφ + 1) +
        (M₀ + M₁) * C'φ * (1 / ((-c₀) * Real.exp 1)) + Mf := by
      gcongr

/-- **$\varepsilon$-Uniform Collocation Loss Boundedness**: when the network boundary value
matches the corrector amplitude $\hat{u}(0;\theta) = -1 - u^0(0)$, `enrichedBurgersLoss ε f pts θ`
is uniformly bounded across all $\varepsilon \in (0, 1]$ on any finite collocation grid `pts` in
$[0, 1]$. -/
theorem exists_uniform_bound_enrichedBurgersLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (hf_int : ∀ x ∈ Set.Icc (0 : ℝ) 1, -(1 / 2 : ℝ) < ∫ s in (1 : ℝ)..x, f s)
    (hc₀_ne : burgersLimitSol f 0 ≠ -1) (θ : TwoLayerParams N₁)
    (hcompat : twoLayerRaw θ 0 = -1 - burgersLimitSol f 0)
    {pts : ι → ℝ} (hpts : ∀ i, pts i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, enrichedBurgersLoss ε f pts θ ≤ K := by
  obtain ⟨M, _, hM⟩ :=
    exists_uniform_bound_burgers_exact_residual hf hf_int hc₀_ne θ hcompat
  refine ⟨M ^ 2, sq_nonneg M, fun ε hε ↦ ?_⟩
  rw [enrichedBurgersLoss_def, NeuralNetwork.physicsLoss_def]
  by_cases hcard : Fintype.card ι = 0
  · rw [hcard, Nat.cast_zero, div_zero]; exact sq_nonneg M
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [div_le_iff₀ hpos]
    calc ∑ i : ι, ‖NeuralNetwork.physicsResidual (burgersOp ε) f
          (enrichedBurgersPINN ε f θ) (pts i)‖ ^ 2
        ≤ ∑ _i : ι, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hM ε hε (pts i) (hpts i)) 2
      _ = M ^ 2 * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Concrete non-vacuity instantiation of `exists_uniform_bound_burgers_exact_residual` on the
paper's constant benchmark $f \equiv -1$ with the compatible single-unit network
$\theta = (0, 2(-1 + \sqrt{3}), 0)$, satisfying $\hat{u}(0;\theta) = -1 + \sqrt{3} =
-1 - u^0(0)$. -/
theorem exists_uniform_bound_burgers_exact_residual_const_neg_one :
    let θ : TwoLayerParams 1 := ⟨fun _ ↦ 0, fun _ ↦ 2 * (-1 + Real.sqrt 3), fun _ ↦ 0⟩
    twoLayerRaw θ 0 = -1 - burgersLimitSol (fun _ ↦ -1) 0 ∧
      ∃ M ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |burgersOp ε (enrichedBurgersPINN ε (fun _ ↦ -1) θ) x - (-1 : ℝ)| ≤ M := by
  let θ : TwoLayerParams 1 := ⟨fun _ ↦ 0, fun _ ↦ 2 * (-1 + Real.sqrt 3), fun _ ↦ 0⟩
  have hcompat : twoLayerRaw θ 0 = -1 - burgersLimitSol (fun _ ↦ -1) 0 := by
    rw [twoLayerRaw_def, burgersLimitSol_const_neg_one_zero]
    simp [θ, Real.sigmoid_zero]
    ring
  exact ⟨hcompat, exists_uniform_bound_burgers_exact_residual
    (contDiff_burgersBenchmarkSource.of_le le_top).contDiffOn
    burgers_inflow_cond_const_neg_one
    burgersLimitSol_const_neg_one_zero_ne_neg_one θ hcompat⟩

end Papers.arxiv_2208_09145
