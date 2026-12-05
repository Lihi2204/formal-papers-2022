module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanz Martin Cheng, Jan ten Thije Boonkkamp,
   "Complete flux scheme for variable velocity fields: coupling between the advection-diffusion
   equation and the Poisson equation for the velocity field", arXiv:2204.03425,
   https://arxiv.org/abs/2204.03425. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2204_03425.CoupledPoisson1D
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Cartesian Complete Flux Scheme and Benchmark Verification

This module formalizes Sections 4 and 5 of Cheng and ten Thije Boonkkamp (`arXiv:2204.03425`):
- Section 4 (`\label{sec:CF_2D}`): the 2D advection-diffusion flux
  $\mathbf{\Gamma}_c = \mu c \mathbf{V} - D \nabla c$ (`line 485`), the Cartesian finite-volume
  conservation balance over rectangular cells (`line 489`), midpoint edge integration
  (`line 504`), the 2D piecewise-constant complete flux scheme (`\eqref{eq:Pec_std_2D}`–
  `\eqref{eq:IF_std_2D}`), the cross-flux integral identity (`lines 526–529`) and total source
  approximations (`\eqref{eq:totsrc_j}`–`\eqref{eq:totsrc_j1}`), and the 2D piecewise-linear
  complete flux scheme (`\eqref{eq:Q_2D}`–`\eqref{eq:IF_pwl_2D_neg}`).
- Section 5 (`\label{sec:NumTests}`): the relative $L^2$ error norm (`line 585`) and exact
  analytical properties of Test Cases 1–3 (`lines 591–741`), including strict positivity of
  velocity $V > 0$ in Test Case 1, antisymmetry of the Poisson source and strict negativity
  of velocity $V < 0$ in Test Case 2, and strict negativity of both velocity components
  $V_1, V_2 < 0$ in Test Case 3.

## Main declarations
- `advDiffFlux2DX`, `advDiffFlux2DY`, `advDiffFlux2D`, `fv_balance_2D_rect`,
  `fv_balance_2D_rect_of_continuous`, `fv_balance_2D_rect_nonvacuous`
- `edgeFluxEastMidpoint`, `pecletStd2DX`, `homFluxStd2DEast`, `inhomFluxStd2DEast`,
  `completeFluxStd2DEast`
- `crossFlux_avg_identity`, `totalSourceEastLeft`, `totalSourceEastRight`
- `velGradParam2DX`, `pecletUpwindPos2DX`, `pecletUpwindNeg2DX`,
  `homFluxPwl2DEastPos`, `homFluxPwl2DEastNeg`, `inhomFluxPwl2DEastPos`, `inhomFluxPwl2DEastNeg`
- `relL2Error1D`, `testCase1Vel`, `testCase1Sol`, `testCase1PoissonSource`,
  `testCase1Vel_pos`, `deriv_testCase1Vel_eq_poissonSource`
- `testCase2Sol`, `testCase2PoissonSource`, `testCase2PoissonSource_antisymm`,
  `testCase2Vel_neg`, `testCase2Vel_neg_A10`, `testCase2Vel_neg_A1000`
- `testCase3Sol`, `testCase3Potential`, `testCase3VelX`, `testCase3VelY`,
  `testCase3VelX_neg`, `testCase3VelY_neg`

## Source correspondence
- `CF_vel_final.tex` Section 4 (`sec:CF_2D`): Eqs. `(33a)`–`(38b)` and lines 485–580
- `CF_vel_final.tex` Section 5 (`sec:NumTests`): lines 583–741
-/

@[expose] public section

namespace Papers.arxiv_2204_03425

open MeasureTheory intervalIntegral

/-! ### Two-Dimensional Advection-Diffusion Flux and Cartesian Finite-Volume Balance -/

/-- Horizontal component $\mathbf{\Gamma}_c \cdot \mathbf{e}_x = \mu c V_1 - D \partial_x c$
of the 2D advection-diffusion flux (`line 485`). -/
noncomputable def advDiffFlux2DX (μ D : ℝ) (V₁ c : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  μ * c x y * V₁ x y - D * deriv (fun t ↦ c t y) x

/-- Vertical component $\mathbf{\Gamma}_c \cdot \mathbf{e}_y = \mu c V_2 - D \partial_y c$
of the 2D advection-diffusion flux (`line 485`). -/
noncomputable def advDiffFlux2DY (μ D : ℝ) (V₂ c : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  μ * c x y * V₂ x y - D * deriv (fun t ↦ c x t) y

/-- Full 2D advection-diffusion flux vector
$\mathbf{\Gamma}_c(x, y) = \mu c(x, y) \mathbf{V}(x, y) - D \nabla c(x, y)$ (`line 485`). -/
noncomputable def advDiffFlux2D (μ D : ℝ) (V : ℝ → ℝ → ℝ × ℝ) (c : ℝ → ℝ → ℝ) (x y : ℝ) :
    ℝ × ℝ :=
  (advDiffFlux2DX μ D (fun a b ↦ (V a b).1) c x y,
   advDiffFlux2DY μ D (fun a b ↦ (V a b).2) c x y)

/-- Two-dimensional Cartesian finite-volume conservation balance (`line 489`):
on a rectangular cell $K = (x_W, x_E) \times (y_S, y_N)$, if
$\partial_x \Gamma_1 + \partial_y \Gamma_2 = s$, then the outward normal flux integral around
$\partial K$ equals $\int_{x_W}^{x_E} \int_{y_S}^{y_N} s(x, y)\,\mathrm{d}y\,\mathrm{d}x$. -/
theorem fv_balance_2D_rect {Γ₁ Γ₂ s : ℝ → ℝ → ℝ} {xW xE yS yN : ℝ}
    (hΓ₁ : ∀ y ∈ Set.uIcc yS yN, ∀ x ∈ Set.uIcc xW xE,
      HasDerivAt (fun t ↦ Γ₁ t y) (s x y - deriv (fun r ↦ Γ₂ x r) y) x)
    (hΓ₂ : ∀ x ∈ Set.uIcc xW xE, ∀ y ∈ Set.uIcc yS yN,
      HasDerivAt (fun r ↦ Γ₂ x r) (deriv (fun r ↦ Γ₂ x r) y) y)
    (hsx : ∀ y ∈ Set.uIcc yS yN,
      IntervalIntegrable (fun x ↦ s x y - deriv (fun r ↦ Γ₂ x r) y) volume xW xE)
    (hdy : ∀ x ∈ Set.uIcc xW xE,
      IntervalIntegrable (fun y ↦ deriv (fun r ↦ Γ₂ x r) y) volume yS yN)
    (hs_y : ∀ x ∈ Set.uIcc xW xE,
      IntervalIntegrable (fun y ↦ s x y) volume yS yN)
    (hs_int : IntervalIntegrable (fun x ↦ ∫ y in yS..yN, s x y) volume xW xE)
    (hdy_int : IntervalIntegrable (fun x ↦ ∫ y in yS..yN, deriv (fun r ↦ Γ₂ x r) y)
      volume xW xE)
    (hfubini : (∫ y in yS..yN, ∫ x in xW..xE, (s x y - deriv (fun r ↦ Γ₂ x r) y)) =
      ∫ x in xW..xE, ∫ y in yS..yN, (s x y - deriv (fun r ↦ Γ₂ x r) y)) :
    (∫ y in yS..yN, (Γ₁ xE y - Γ₁ xW y)) + (∫ x in xW..xE, (Γ₂ x yN - Γ₂ x yS)) =
      ∫ x in xW..xE, ∫ y in yS..yN, s x y := by
  have hx_eq : ∀ y ∈ Set.uIcc yS yN,
      Γ₁ xE y - Γ₁ xW y = ∫ x in xW..xE, (s x y - deriv (fun r ↦ Γ₂ x r) y) := by
    intro y hy
    exact (integral_eq_sub_of_hasDerivAt (hΓ₁ y hy) (hsx y hy)).symm
  have hy_eq : ∀ x ∈ Set.uIcc xW xE,
      Γ₂ x yN - Γ₂ x yS = ∫ y in yS..yN, deriv (fun r ↦ Γ₂ x r) y := by
    intro x hx
    exact (integral_eq_sub_of_hasDerivAt (hΓ₂ x hx) (hdy x hx)).symm
  have h1 : (∫ y in yS..yN, (Γ₁ xE y - Γ₁ xW y)) =
      ∫ y in yS..yN, ∫ x in xW..xE, (s x y - deriv (fun r ↦ Γ₂ x r) y) :=
    integral_congr hx_eq
  have h2 : (∫ x in xW..xE, (Γ₂ x yN - Γ₂ x yS)) =
      ∫ x in xW..xE, ∫ y in yS..yN, deriv (fun r ↦ Γ₂ x r) y :=
    integral_congr hy_eq
  have h3 : (∫ x in xW..xE, ∫ y in yS..yN, (s x y - deriv (fun r ↦ Γ₂ x r) y)) =
      (∫ x in xW..xE, ∫ y in yS..yN, s x y) -
        ∫ x in xW..xE, ∫ y in yS..yN, deriv (fun r ↦ Γ₂ x r) y := by
    have hcongr : (∫ x in xW..xE, ∫ y in yS..yN, (s x y - deriv (fun r ↦ Γ₂ x r) y)) =
        ∫ x in xW..xE, ((∫ y in yS..yN, s x y) -
          ∫ y in yS..yN, deriv (fun r ↦ Γ₂ x r) y) :=
      integral_congr fun x hx ↦ integral_sub (hs_y x hx) (hdy x hx)
    rw [hcongr, integral_sub hs_int hdy_int]
  rw [h1, h2, hfubini, h3]
  ring

private lemma intervalIntegrable_integral_of_continuousOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.uIcc a b ×ˢ Set.uIcc c d)) :
    IntervalIntegrable (fun x ↦ ∫ y in c..d, f x y) volume a b := by
  have hintOn : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 p.2)
      (Set.uIoc a b ×ˢ Set.uIoc c d) volume :=
    (hf.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((volume.restrict (Set.uIoc a b)).prod (volume.restrict (Set.uIoc c d))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hsmul : Integrable (fun x ↦ ∫ y in c..d, f x y) (volume.restrict (Set.uIoc a b)) := by
    simp_rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
    exact hprod.integral_prod_left.smul (if c ≤ d then (1 : ℝ) else -1)
  exact intervalIntegrable_iff.mpr hsmul

/-- Two-dimensional Cartesian finite-volume conservation balance derived directly from joint
continuity of the source $s$ and vertical flux derivative $\partial_y \Gamma_2$ on the closed
rectangular cell $[x_W, x_E] \times [y_S, y_N]$, proving Fubini's theorem internally. -/
theorem fv_balance_2D_rect_of_continuous {Γ₁ Γ₂ s : ℝ → ℝ → ℝ} {xW xE yS yN : ℝ}
    (hΓ₁ : ∀ y ∈ Set.uIcc yS yN, ∀ x ∈ Set.uIcc xW xE,
      HasDerivAt (fun t ↦ Γ₁ t y) (s x y - deriv (fun r ↦ Γ₂ x r) y) x)
    (hΓ₂ : ∀ x ∈ Set.uIcc xW xE, ∀ y ∈ Set.uIcc yS yN,
      HasDerivAt (fun r ↦ Γ₂ x r) (deriv (fun r ↦ Γ₂ x r) y) y)
    (hs : ContinuousOn (fun p : ℝ × ℝ ↦ s p.1 p.2) (Set.uIcc xW xE ×ˢ Set.uIcc yS yN))
    (hdy : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun r ↦ Γ₂ p.1 r) p.2)
      (Set.uIcc xW xE ×ˢ Set.uIcc yS yN)) :
    (∫ y in yS..yN, (Γ₁ xE y - Γ₁ xW y)) + (∫ x in xW..xE, (Γ₂ x yN - Γ₂ x yS)) =
      ∫ x in xW..xE, ∫ y in yS..yN, s x y := by
  have hdiff : ContinuousOn (fun p : ℝ × ℝ ↦ s p.1 p.2 - deriv (fun r ↦ Γ₂ p.1 r) p.2)
      (Set.uIcc xW xE ×ˢ Set.uIcc yS yN) := hs.sub hdy
  have hdiff_int : IntegrableOn
      (Function.uncurry (fun x y ↦ s x y - deriv (fun r ↦ Γ₂ x r) y))
      (Set.uIoc xW xE ×ˢ Set.uIoc yS yN) volume :=
    (hdiff.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)
  refine fv_balance_2D_rect hΓ₁ hΓ₂ ?_ ?_ ?_ ?_ ?_
    (MeasureTheory.intervalIntegral_intervalIntegral_swap hdiff_int).symm
  · intro y hy
    exact (hdiff.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx ↦ ⟨hx, hy⟩)).intervalIntegrable
  · intro x hx
    exact (hdy.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨hx, hy⟩)).intervalIntegrable
  · intro x hx
    exact (hs.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy ↦ ⟨hx, hy⟩)).intervalIntegrable
  · exact intervalIntegrable_integral_of_continuousOn hs
  · exact intervalIntegrable_integral_of_continuousOn hdy

private lemma hasDerivAt_sq (z : ℝ) : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * z) z := by
  simpa [sq, two_mul, Pi.mul_def] using (hasDerivAt_id' z).mul (hasDerivAt_id' z)

/-- Unconditional non-degenerate witness for `fv_balance_2D_rect_of_continuous` on the unit
square $[0, 1]^2$ with the non-constant 2D flux $\Gamma_1(x, y) = x^2 y$,
$\Gamma_2(x, y) = x y^2$, and source $s(x, y) = 4 x y$. -/
theorem fv_balance_2D_rect_nonvacuous :
    (∫ y in (0 : ℝ)..1, ((1 : ℝ) ^ 2 * y - (0 : ℝ) ^ 2 * y)) +
        (∫ x in (0 : ℝ)..1, (x * (1 : ℝ) ^ 2 - x * (0 : ℝ) ^ 2)) =
      ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, (4 * x * y : ℝ) := by
  have hd₂ : ∀ x y : ℝ, HasDerivAt (fun r : ℝ ↦ x * r ^ 2) (2 * x * y) y := fun x y ↦
    ((hasDerivAt_sq y).const_mul x).congr_deriv (by ring)
  have hderiv₂ : ∀ x y : ℝ, deriv (fun r : ℝ ↦ x * r ^ 2) y = 2 * x * y :=
    fun x y ↦ (hd₂ x y).deriv
  refine fv_balance_2D_rect_of_continuous
    (Γ₁ := fun x y ↦ x ^ 2 * y) (Γ₂ := fun x y ↦ x * y ^ 2) (s := fun x y ↦ 4 * x * y)
    ?_ ?_ ?_ ?_
  · intro y _ x _
    rw [hderiv₂ x y]
    exact ((hasDerivAt_sq x).mul_const y).congr_deriv (by ring)
  · intro x _ y _
    rw [hderiv₂ x y]
    exact hd₂ x y
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 4 * p.1 * p.2).continuousOn
  · have hfn : (fun p : ℝ × ℝ ↦ deriv (fun r : ℝ ↦ p.1 * r ^ 2) p.2) =
        fun p : ℝ × ℝ ↦ 2 * p.1 * p.2 := funext fun p ↦ hderiv₂ p.1 p.2
    rw [hfn]
    exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ 2 * p.1 * p.2).continuousOn

/-- Midpoint approximation $F_{K,\sigma_E} = \Delta y (\mathbf{\Gamma}_c(x_{j+1/2}, y_k)
\cdot \mathbf{e}_x)$ for the integrated flux across the eastern edge (`line 504`). -/
noncomputable def edgeFluxEastMidpoint (Δy Γx_half : ℝ) : ℝ :=
  Δy * Γx_half

/-! ### 2D Piecewise-Constant Complete Flux and Cross-Fluxes (`lines 514–550`) -/

/-- Horizontal interface Péclet number
$\mathrm{Pe}_{j+1/2,k} = \frac{\mu}{D} (\mathbf{V}_{j+1/2,k} \cdot \mathbf{e}_x) \Delta x$
(`\eqref{eq:Pec_std_2D}`). -/
noncomputable def pecletStd2DX (μ D Δx V₁_half : ℝ) : ℝ :=
  (μ / D) * V₁_half * Δx

theorem pecletStd2DX_eq_pecletStd (μ D Δx V₁_half : ℝ) :
    pecletStd2DX μ D Δx V₁_half = pecletStd μ D Δx V₁_half :=
  rfl

/-- 2D piecewise-constant homogeneous eastern edge flux (`\eqref{eq:HF_std_2D}`):
$F_{K,\sigma_E}^{\mathrm{h}} = -\frac{D\Delta y}{\Delta x}
\big(B(\mathrm{Pe}_{j+1/2,k}) c_{j+1,k} - B(-\mathrm{Pe}_{j+1/2,k}) c_{j,k}\big)$. -/
noncomputable def homFluxStd2DEast (D Δx Δy Pe c_jk c_j1k : ℝ) : ℝ :=
  -(D * Δy / Δx) * (bernoulliB Pe * c_j1k - bernoulliB (-Pe) * c_jk)

theorem homFluxStd2DEast_eq_mul_1D (D Δx Δy Pe c_jk c_j1k : ℝ) :
    homFluxStd2DEast D Δx Δy Pe c_jk c_j1k = Δy * homFluxStd1D D Δx Pe c_jk c_j1k := by
  rw [homFluxStd2DEast, homFluxStd1D_def]
  ring

/-- 2D piecewise-constant inhomogeneous eastern edge flux (`\eqref{eq:IF_std_2D}`):
$F_{K,\sigma_E}^{\mathrm{i}} = -\Delta y \Delta x
\big(W(\mathrm{Pe}_{j+1/2,k}) \tilde{s}_{j+1,k}^E -
W(-\mathrm{Pe}_{j+1/2,k}) \tilde{s}_{j,k}^E\big)$. -/
noncomputable def inhomFluxStd2DEast (Δx Δy Pe stilde_jk stilde_j1k : ℝ) : ℝ :=
  -(Δy * Δx) * (weightW Pe * stilde_j1k - weightW (-Pe) * stilde_jk)

theorem inhomFluxStd2DEast_eq_mul_1D (Δx Δy Pe stilde_jk stilde_j1k : ℝ) :
    inhomFluxStd2DEast Δx Δy Pe stilde_jk stilde_j1k =
      Δy * inhomFluxStd1D Δx Pe stilde_jk stilde_j1k := by
  rw [inhomFluxStd2DEast, inhomFluxStd1D_def]
  ring

/-- Total 2D piecewise-constant eastern edge flux (`\eqref{eq:fluxes_std_2D}`). -/
noncomputable def completeFluxStd2DEast (D Δx Δy Pe c_jk c_j1k stilde_jk stilde_j1k : ℝ) : ℝ :=
  homFluxStd2DEast D Δx Δy Pe c_jk c_j1k +
    inhomFluxStd2DEast Δx Δy Pe stilde_jk stilde_j1k

/-- Exact cross-flux half-cell average identity (`lines 526–529`):
$\frac{2}{\Delta x \Delta y} \int_{x_j}^{x_{j+1/2}} \int_{y_{k-1/2}}^{y_{k+1/2}}
\frac{\partial}{\partial y}(\mathbf{\Gamma}_c \cdot \mathbf{e}_y)\,\mathrm{d}y\,\mathrm{d}x =
\frac{2}{\Delta x \Delta y}\left(
\int_{x_j}^{x_{j+1/2}} (\mathbf{\Gamma}_c \cdot \mathbf{e}_y)(x, y_{k+1/2})\,\mathrm{d}x -
\int_{x_j}^{x_{j+1/2}} (\mathbf{\Gamma}_c \cdot \mathbf{e}_y)(x, y_{k-1/2})\,\mathrm{d}x\right)$. -/
theorem crossFlux_avg_identity {Γ₂ : ℝ → ℝ → ℝ} {x_j x_half yS yN Δx Δy : ℝ}
    (hΓ₂ : ∀ x ∈ Set.uIcc x_j x_half, ∀ y ∈ Set.uIcc yS yN,
      HasDerivAt (fun r ↦ Γ₂ x r) (deriv (fun r ↦ Γ₂ x r) y) y)
    (hdy : ∀ x ∈ Set.uIcc x_j x_half,
      IntervalIntegrable (fun y ↦ deriv (fun r ↦ Γ₂ x r) y) volume yS yN)
    (hN : IntervalIntegrable (fun x ↦ Γ₂ x yN) volume x_j x_half)
    (hS : IntervalIntegrable (fun x ↦ Γ₂ x yS) volume x_j x_half) :
    (2 / (Δx * Δy)) *
        (∫ x in x_j..x_half, ∫ y in yS..yN, deriv (fun r ↦ Γ₂ x r) y) =
      (2 / (Δx * Δy)) *
        ((∫ x in x_j..x_half, Γ₂ x yN) - (∫ x in x_j..x_half, Γ₂ x yS)) := by
  have hy_eq : ∀ x ∈ Set.uIcc x_j x_half,
      (∫ y in yS..yN, deriv (fun r ↦ Γ₂ x r) y) = Γ₂ x yN - Γ₂ x yS :=
    fun x hx ↦ integral_eq_sub_of_hasDerivAt (hΓ₂ x hx) (hdy x hx)
  rw [integral_congr hy_eq, integral_sub hN hS]

/-- Discrete total source $\tilde{s}_{j,k}^E = s_{j,k} - \frac{1}{\Delta x \Delta y}
(F_{K,\sigma_N}^{\mathrm{h}} + F_{K,\sigma_S}^{\mathrm{h}})$ on the left half-cell
(`\eqref{eq:totsrc_j}`). -/
noncomputable def totalSourceEastLeft (s_jk Δx Δy F_KN_h F_KS_h : ℝ) : ℝ :=
  s_jk - (1 / (Δx * Δy)) * (F_KN_h + F_KS_h)

/-- Discrete total source $\tilde{s}_{j+1,k}^E = s_{j+1,k} - \frac{1}{\Delta x \Delta y}
(F_{E,\sigma_N}^{\mathrm{h}} + F_{E,\sigma_S}^{\mathrm{h}})$ on the right half-cell
(`\eqref{eq:totsrc_j1}`). -/
noncomputable def totalSourceEastRight (s_j1k Δx Δy F_EN_h F_ES_h : ℝ) : ℝ :=
  s_j1k - (1 / (Δx * Δy)) * (F_EN_h + F_ES_h)

/-! ### 2D Piecewise-Linear Complete Flux (`\eqref{eq:Q_2D}`–`\eqref{eq:IF_pwl_2D_neg}`) -/

/-- Horizontal velocity-gradient correction parameter
$Q_{j+1/2,k} = \frac{\mu}{D} \frac{\partial V_1}{\partial x}(x_{j+1/2}, y_k) \frac{\Delta x^2}{2}$
(`\eqref{eq:Q_2D}`). -/
noncomputable def velGradParam2DX (μ D Δx Vx₁_half : ℝ) : ℝ :=
  (μ / D) * Vx₁_half * (Δx ^ 2 / 2)

/-- 2D upwind-adjusted Péclet number for positive horizontal velocity (`line 558`). -/
noncomputable def pecletUpwindPos2DX (Pe Q α : ℝ) : ℝ :=
  Pe - α * Q

/-- 2D upwind-adjusted Péclet number for negative horizontal velocity (`line 559`). -/
noncomputable def pecletUpwindNeg2DX (Pe Q α : ℝ) : ℝ :=
  Pe + α * Q

/-- 2D piecewise-linear homogeneous eastern edge flux for $\mathrm{Pe}_{j+1/2,k} > 0$
(`\eqref{eq:HF_pwl_2D_pos}`). -/
noncomputable def homFluxPwl2DEastPos (D Δx Δy Pe Q α c_jk c_j1k : ℝ) : ℝ :=
  -(D * Δy / Δx) * (Real.exp (-α * Q) * bernoulliB (pecletUpwindPos2DX Pe Q α) * c_j1k -
    bernoulliB (-pecletUpwindPos2DX Pe Q α) * c_jk)

theorem homFluxPwl2DEastPos_eq_mul_1D (D Δx Δy Pe Q α c_jk c_j1k : ℝ) :
    homFluxPwl2DEastPos D Δx Δy Pe Q α c_jk c_j1k =
      Δy * homFluxPwlPos1D D Δx Pe Q α c_jk c_j1k := by
  rw [homFluxPwl2DEastPos, homFluxPwlPos1D_def, pecletUpwindPos2DX, pecletUpwindPos_def]
  ring

/-- 2D piecewise-linear homogeneous eastern edge flux for $\mathrm{Pe}_{j+1/2,k} < 0$
(`\eqref{eq:HF_pwl_2D_neg}`). -/
noncomputable def homFluxPwl2DEastNeg (D Δx Δy Pe Q α c_jk c_j1k : ℝ) : ℝ :=
  -(D * Δy / Δx) * (bernoulliB (pecletUpwindNeg2DX Pe Q α) * c_j1k -
    Real.exp (-α * Q) * bernoulliB (-pecletUpwindNeg2DX Pe Q α) * c_jk)

theorem homFluxPwl2DEastNeg_eq_mul_1D (D Δx Δy Pe Q α c_jk c_j1k : ℝ) :
    homFluxPwl2DEastNeg D Δx Δy Pe Q α c_jk c_j1k =
      Δy * homFluxPwlNeg1D D Δx Pe Q α c_jk c_j1k := by
  rw [homFluxPwl2DEastNeg, homFluxPwlNeg1D_def, pecletUpwindNeg2DX, pecletUpwindNeg_def]
  ring

/-- 2D piecewise-linear inhomogeneous eastern edge flux for $\mathrm{Pe}_{j+1/2,k} > 0$
(`\eqref{eq:IF_pwl_2D_pos}`). -/
noncomputable def inhomFluxPwl2DEastPos (Δx Δy Pe Q α stilde_jk stilde_j1k : ℝ) : ℝ :=
  -(Δy * Δx) *
    (weightWTilde (pecletUpwindPos2DX Pe Q α) (-(3 / 4) * α * Q) * stilde_j1k -
      weightWTilde (-pecletUpwindPos2DX Pe Q α) ((1 / 4) * α * Q) * stilde_jk)

theorem inhomFluxPwl2DEastPos_eq_mul_1D (Δx Δy Pe Q α stilde_jk stilde_j1k : ℝ) :
    inhomFluxPwl2DEastPos Δx Δy Pe Q α stilde_jk stilde_j1k =
      Δy * inhomFluxPwlPos1D Δx Pe Q α stilde_jk stilde_j1k := by
  rw [inhomFluxPwl2DEastPos, inhomFluxPwlPos1D_def, pecletUpwindPos2DX, pecletUpwindPos_def]
  ring

/-- 2D piecewise-linear inhomogeneous eastern edge flux for $\mathrm{Pe}_{j+1/2,k} < 0$
(`\eqref{eq:IF_pwl_2D_neg}`). -/
noncomputable def inhomFluxPwl2DEastNeg (Δx Δy Pe Q α stilde_jk stilde_j1k : ℝ) : ℝ :=
  -(Δy * Δx) *
    (weightWTilde (pecletUpwindNeg2DX Pe Q α) (-(1 / 4) * α * Q) * stilde_j1k -
      weightWTilde (-pecletUpwindNeg2DX Pe Q α) (-(5 / 4) * α * Q) * stilde_jk)

theorem inhomFluxPwl2DEastNeg_eq_mul_1D (Δx Δy Pe Q α stilde_jk stilde_j1k : ℝ) :
    inhomFluxPwl2DEastNeg Δx Δy Pe Q α stilde_jk stilde_j1k =
      Δy * inhomFluxPwlNeg1D Δx Pe Q α stilde_jk stilde_j1k := by
  rw [inhomFluxPwl2DEastNeg, inhomFluxPwlNeg1D_def, pecletUpwindNeg2DX, pecletUpwindNeg_def]
  ring

@[simp]
theorem homFluxPwl2DEastPos_of_mul_eq_zero {D Δx Δy Pe Q α c_jk c_j1k : ℝ} (h : α * Q = 0) :
    homFluxPwl2DEastPos D Δx Δy Pe Q α c_jk c_j1k =
      homFluxStd2DEast D Δx Δy Pe c_jk c_j1k := by
  rw [homFluxPwl2DEastPos_eq_mul_1D, homFluxPwlPos1D_of_mul_eq_zero h, homFluxStd2DEast_eq_mul_1D]

@[simp]
theorem homFluxPwl2DEastNeg_of_mul_eq_zero {D Δx Δy Pe Q α c_jk c_j1k : ℝ} (h : α * Q = 0) :
    homFluxPwl2DEastNeg D Δx Δy Pe Q α c_jk c_j1k =
      homFluxStd2DEast D Δx Δy Pe c_jk c_j1k := by
  rw [homFluxPwl2DEastNeg_eq_mul_1D, homFluxPwlNeg1D_of_mul_eq_zero h, homFluxStd2DEast_eq_mul_1D]

@[simp]
theorem inhomFluxPwl2DEastPos_of_mul_eq_zero {Δx Δy Pe Q α stilde_jk stilde_j1k : ℝ}
    (h : α * Q = 0) :
    inhomFluxPwl2DEastPos Δx Δy Pe Q α stilde_jk stilde_j1k =
      inhomFluxStd2DEast Δx Δy Pe stilde_jk stilde_j1k := by
  rw [inhomFluxPwl2DEastPos_eq_mul_1D, inhomFluxPwlPos1D_of_mul_eq_zero h,
    inhomFluxStd2DEast_eq_mul_1D]

@[simp]
theorem inhomFluxPwl2DEastNeg_of_mul_eq_zero {Δx Δy Pe Q α stilde_jk stilde_j1k : ℝ}
    (h : α * Q = 0) :
    inhomFluxPwl2DEastNeg Δx Δy Pe Q α stilde_jk stilde_j1k =
      inhomFluxStd2DEast Δx Δy Pe stilde_jk stilde_j1k := by
  rw [inhomFluxPwl2DEastNeg_eq_mul_1D, inhomFluxPwlNeg1D_of_mul_eq_zero h,
    inhomFluxStd2DEast_eq_mul_1D]

/-! ### Section 5: Relative $L^2$ Error Norm and Analytical Benchmark Properties -/

/-- Relative $L^2$ error $\|E\|_2 = \|c^* - c\|_2 / \|c^*\|_2$ on $(0, 1)$ (`line 585`). -/
noncomputable def relL2Error1D (c_exact c_num : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (c_exact x - c_num x) ^ 2) /
    Real.sqrt (∫ x in (0 : ℝ)..1, (c_exact x) ^ 2)

theorem relL2Error1D_nonneg (c_exact c_num : ℝ → ℝ) :
    0 ≤ relL2Error1D c_exact c_num :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

@[simp]
theorem relL2Error1D_self (c_exact : ℝ → ℝ) :
    relL2Error1D c_exact c_exact = 0 := by
  simp [relL2Error1D]

/-- Test Case 1 velocity field $V(x) = 1 - 0.95 \sin(\pi x)$ (`line 592`). -/
noncomputable def testCase1Vel (x : ℝ) : ℝ :=
  1 - (19 / 20) * Real.sin (Real.pi * x)

/-- Test Case 1 exact concentration profile (`line 594`):
$c^*(x) = 0.2 \sin(\pi x) + \frac{e^{(x-1)/D} - e^{-1/D}}{1 - e^{-1/D}}$. -/
noncomputable def testCase1Sol (D x : ℝ) : ℝ :=
  (1 / 5) * Real.sin (Real.pi * x) +
    (Real.exp ((x - 1) / D) - Real.exp (-1 / D)) / (1 - Real.exp (-1 / D))

/-- Test Case 1 Poisson source term $s_{\mathrm{P}}(x) = -0.95\pi\cos(\pi x)$ (`line 596`). -/
noncomputable def testCase1PoissonSource (x : ℝ) : ℝ :=
  -(19 / 20) * Real.pi * Real.cos (Real.pi * x)

/-- Strict positivity of the Test Case 1 velocity field: $V(x) > 0$ for all $x \in \mathbb{R}$
(`line 596`), ensuring that the positive-velocity fluxes `\eqref{eq:HF_IBP_pos_asymp}` and
`\eqref{eq:IF_IBP_pos_asymp}` are upwind throughout $(0, 1)$. -/
theorem testCase1Vel_pos (x : ℝ) : 0 < testCase1Vel x := by
  rw [testCase1Vel]
  have hsin : Real.sin (Real.pi * x) ≤ 1 := Real.sin_le_one (Real.pi * x)
  linarith

/-- Derivative identity $V'(x) = s_{\mathrm{P}}(x)$ for Test Case 1 (`line 596`). -/
theorem deriv_testCase1Vel_eq_poissonSource (x : ℝ) :
    deriv testCase1Vel x = testCase1PoissonSource x := by
  have hd : HasDerivAt testCase1Vel (testCase1PoissonSource x) x := by
    have harg : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      simpa [id_def] using (hasDerivAt_id x).const_mul Real.pi
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) x :=
      (Real.hasDerivAt_sin _).comp x harg
    have hmul : HasDerivAt (fun t : ℝ ↦ (19 / 20 : ℝ) * Real.sin (Real.pi * t))
        ((19 / 20 : ℝ) * (Real.cos (Real.pi * x) * Real.pi)) x :=
      hsin.const_mul (19 / 20 : ℝ)
    have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - (19 / 20 : ℝ) * Real.sin (Real.pi * t))
        (-((19 / 20 : ℝ) * (Real.cos (Real.pi * x) * Real.pi))) x :=
      hmul.const_sub (1 : ℝ)
    refine hsub.congr_deriv ?_
    rw [testCase1PoissonSource]
    ring
  exact hd.deriv

/-- Boundary values $c^*(0) = 0$ and $c^*(1) = 1$ for Test Case 1 whenever $D > 0$. -/
theorem testCase1Sol_zero (D : ℝ) : testCase1Sol D 0 = 0 := by
  rw [testCase1Sol]
  have h0 : (0 - 1) / D = -1 / D := by ring
  rw [mul_zero, Real.sin_zero, h0]
  ring

theorem testCase1Sol_one {D : ℝ} (hD : 0 < D) : testCase1Sol D 1 = 1 := by
  rw [testCase1Sol]
  have hpi : Real.sin (Real.pi * 1) = 0 := by
    rw [mul_one]
    exact Real.sin_pi
  have h0 : (1 - 1) / D = 0 := by ring
  rw [hpi, h0, Real.exp_zero]
  have hden : 1 - Real.exp (-1 / D) ≠ 0 := by
    intro h0'
    have heq : Real.exp (-1 / D) = Real.exp 0 := by linarith [Real.exp_zero]
    have hneg : -1 / D < 0 := div_neg_of_neg_of_pos (by norm_num) hD
    exact hneg.ne (Real.exp_injective heq)
  rw [div_self hden]
  ring

/-- Test Case 2 exact concentration profile $c^*(x) = \sin(\pi x)$ (`line 646`). -/
noncomputable def testCase2Sol (x : ℝ) : ℝ :=
  Real.sin (Real.pi * x)

/-- Test Case 2 localized Poisson source
$s_{\mathrm{P}}(x) = -A (e^{-1000 x^2} - e^{-1000(1 - x)^2})$ (`line 649`). -/
noncomputable def testCase2PoissonSource (A x : ℝ) : ℝ :=
  -A * (Real.exp (-1000 * x ^ 2) - Real.exp (-1000 * (1 - x) ^ 2))

/-- Odd reflection symmetry $s_{\mathrm{P}}(1 - x) = -s_{\mathrm{P}}(x)$ of the Test Case 2
Poisson source about $x = 1/2$. -/
theorem testCase2PoissonSource_antisymm (A x : ℝ) :
    testCase2PoissonSource A (1 - x) = -testCase2PoissonSource A x := by
  rw [testCase2PoissonSource, testCase2PoissonSource]
  have h1 : 1 - (1 - x) = x := by ring
  rw [h1]
  ring

@[simp]
theorem testCase2PoissonSource_half (A : ℝ) :
    testCase2PoissonSource A 2⁻¹ = 0 := by
  rw [testCase2PoissonSource]
  have h1 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by ring
  rw [h1]
  ring

private lemma integral_exp_neg_1000_sq_half_le :
    (∫ t in (0 : ℝ)..(1 / 2), Real.exp (-1000 * t ^ 2)) ≤ 9 / 200 := by
  have hcont : Continuous fun t : ℝ ↦ Real.exp (-1000 * t ^ 2) := by fun_prop
  have hsplit : (∫ t in (0 : ℝ)..(1 / 2), Real.exp (-1000 * t ^ 2)) =
      (∫ t in (0 : ℝ)..(1 / 50), Real.exp (-1000 * t ^ 2)) +
        ∫ t in (1 / 50 : ℝ)..(1 / 2), Real.exp (-1000 * t ^ 2) :=
    (integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have h1 : (∫ t in (0 : ℝ)..(1 / 50), Real.exp (-1000 * t ^ 2)) ≤ 1 / 50 := by
    have hle := integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1 / 50)
      (hcont.intervalIntegrable _ _) intervalIntegrable_const
      fun t _ ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    simpa [intervalIntegral.integral_const] using hle
  have h2 : (∫ t in (1 / 50 : ℝ)..(1 / 2), Real.exp (-1000 * t ^ 2)) ≤ 1 / 40 := by
    have hcont_g : Continuous fun t : ℝ ↦ 50 * t * Real.exp (-1000 * t ^ 2) := by fun_prop
    have hle : (∫ t in (1 / 50 : ℝ)..(1 / 2), Real.exp (-1000 * t ^ 2)) ≤
        ∫ t in (1 / 50 : ℝ)..(1 / 2), 50 * t * Real.exp (-1000 * t ^ 2) :=
      integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
        (hcont_g.intervalIntegrable _ _) fun t ht ↦ by
          nlinarith [ht.1, (Real.exp_pos (-1000 * t ^ 2)).le]
    have hftc : (∫ t in (1 / 50 : ℝ)..(1 / 2), 50 * t * Real.exp (-1000 * t ^ 2)) =
        (-(1 / 40 : ℝ) * Real.exp (-1000 * (1 / 2 : ℝ) ^ 2)) -
          (-(1 / 40 : ℝ) * Real.exp (-1000 * (1 / 50 : ℝ) ^ 2)) := by
      refine integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ ↦ -(1 / 40 : ℝ) * Real.exp (-1000 * s ^ 2))
        (fun t _ ↦ ?_) (hcont_g.intervalIntegrable _ _)
      have hsq := ((hasDerivAt_sq t).const_mul (-1000 : ℝ)).congr_deriv (by ring : -1000 * (2 * t) =
        -2000 * t)
      exact (((Real.hasDerivAt_exp _).comp t hsq).const_mul (-(1 / 40 : ℝ))).congr_deriv (by ring)
    have he1 : Real.exp (-1000 * (1 / 50 : ℝ) ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith [(Real.exp_pos (-1000 * (1 / 2 : ℝ) ^ 2)).le]
  linarith

/-- Strict negativity of the Test Case 2 velocity field: for any amplitude $0 \le A \le 5000$,
any solution $V$ of $V' = s_{\mathrm{P}}$ on $[0, 1]$ with $\int_0^1 V(x)\,\mathrm{d}x = -300$
(corresponding to $V = -\varphi'$ with Dirichlet boundary conditions $\varphi(0) = -300$,
$\varphi(1) = 0$) satisfies $V(x) < 0$ for all $x \in [0, 1]$. -/
theorem testCase2Vel_neg {A : ℝ} {V : ℝ → ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 5000)
    (hV : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt V (testCase2PoissonSource A x) x)
    (havg : (∫ x in (0 : ℝ)..1, V x) = -300) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, V x < 0 := by
  have hs_cont : Continuous (testCase2PoissonSource A) := by
    change Continuous fun x : ℝ ↦
      -A * (Real.exp (-1000 * x ^ 2) - Real.exp (-1000 * (1 - x) ^ 2))
    fun_prop
  have hV_int : IntervalIntegrable V volume 0 1 := by
    have hV_cont : ContinuousOn V (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact fun x hx ↦ (hV x hx).continuousAt.continuousWithinAt
    exact hV_cont.intervalIntegrable
  have hs_nonpos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), testCase2PoissonSource A t ≤ 0 := by
    intro t ht
    rw [testCase2PoissonSource]
    have hexp : Real.exp (-1000 * (1 - t) ^ 2) ≤ Real.exp (-1000 * t ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    nlinarith
  have hs_nonneg : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, 0 ≤ testCase2PoissonSource A t := by
    intro t ht
    have h1 := hs_nonpos (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [testCase2PoissonSource_antisymm] at h1
    linarith
  have hftc : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      (∫ t in a..b, testCase2PoissonSource A t) = V b - V a := fun a b ha hb ↦
    integral_eq_sub_of_hasDerivAt (fun t ht ↦ hV t (Set.uIcc_subset_Icc ha hb ht))
      (hs_cont.intervalIntegrable a b)
  have hsymm_int : (∫ t in (0 : ℝ)..1, testCase2PoissonSource A t) = 0 := by
    have h1 : (∫ t in (0 : ℝ)..1, testCase2PoissonSource A (1 - t)) =
        ∫ t in (0 : ℝ)..1, testCase2PoissonSource A t := by
      simp [intervalIntegral.integral_comp_sub_left]
    have h2 : (∫ t in (0 : ℝ)..1, testCase2PoissonSource A (1 - t)) =
        -(∫ t in (0 : ℝ)..1, testCase2PoissonSource A t) := by
      simp_rw [testCase2PoissonSource_antisymm]
      exact intervalIntegral.integral_neg
    linarith
  have hV10 : V 1 = V 0 := by
    have := hftc 0 1 ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
    linarith
  have hdec : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → V b ≤ V a := by
    intro a b ha hab hb
    have hsub := hftc a b ⟨ha, by linarith⟩ ⟨by linarith, by linarith⟩
    have hneg : (∫ t in a..b, testCase2PoissonSource A t) ≤ 0 := by
      simpa using integral_mono_on hab (hs_cont.intervalIntegrable a b) intervalIntegrable_const
        fun t ht ↦ hs_nonpos t ⟨ha.trans ht.1, ht.2.trans hb⟩
    linarith
  have hinc : ∀ a b : ℝ, 1 / 2 ≤ a → a ≤ b → b ≤ 1 → V a ≤ V b := by
    intro a b ha hab hb
    have hsub := hftc a b ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩
    have hpos : 0 ≤ ∫ t in a..b, testCase2PoissonSource A t := by
      simpa using integral_mono_on hab intervalIntegrable_const (hs_cont.intervalIntegrable a b)
        fun t ht ↦ hs_nonneg t ⟨ha.trans ht.1, ht.2.trans hb⟩
    linarith
  have hVhalf_bound : V (1 / 2) ≤ -300 := by
    have hle := integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) intervalIntegrable_const hV_int
      fun y hy ↦ (le_total y (1 / 2)).elim (fun h ↦ hdec y (1 / 2) hy.1 h le_rfl)
        (fun h ↦ hinc (1 / 2) y le_rfl h hy.2)
    simpa [intervalIntegral.integral_const, havg] using hle
  have hdrop : V 0 - V (1 / 2) ≤ A * (9 / 200) := by
    have hsub := hftc 0 (1 / 2) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have hcont_exp : Continuous fun t : ℝ ↦ A * Real.exp (-1000 * t ^ 2) := by fun_prop
    have hle : (∫ t in (0 : ℝ)..(1 / 2), -testCase2PoissonSource A t) ≤
        ∫ t in (0 : ℝ)..(1 / 2), A * Real.exp (-1000 * t ^ 2) :=
      integral_mono_on (by norm_num) (hs_cont.neg.intervalIntegrable _ _)
        (hcont_exp.intervalIntegrable _ _) fun t _ ↦ by
          rw [testCase2PoissonSource]
          nlinarith [(Real.exp_pos (-1000 * (1 - t) ^ 2)).le]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hle
    have hgauss := integral_exp_neg_1000_sq_half_le
    nlinarith
  intro x hx
  have hle_V0 : V x ≤ V 0 := (le_total x (1 / 2)).elim (fun h ↦ hdec 0 x le_rfl hx.1 h)
    (fun h ↦ (hinc x 1 h hx.2 le_rfl).trans hV10.le)
  nlinarith

/-- Test Case 2 velocity negativity for the moderately steep source $A = 10$. -/
theorem testCase2Vel_neg_A10 {V : ℝ → ℝ}
    (hV : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt V (testCase2PoissonSource 10 x) x)
    (havg : (∫ x in (0 : ℝ)..1, V x) = -300) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, V x < 0 :=
  testCase2Vel_neg (by norm_num) (by norm_num) hV havg

/-- Test Case 2 velocity negativity for the steep source $A = 1000$. -/
theorem testCase2Vel_neg_A1000 {V : ℝ → ℝ}
    (hV : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt V (testCase2PoissonSource 1000 x) x)
    (havg : (∫ x in (0 : ℝ)..1, V x) = -300) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, V x < 0 :=
  testCase2Vel_neg (by norm_num) (by norm_num) hV havg

/-- Test Case 3 exact 2D concentration profile $c^*(x, y) = \sin(\pi x)\sin(\pi y)$
(`line 728`). -/
noncomputable def testCase3Sol (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.sin (Real.pi * y)

/-- Test Case 3 Poisson potential
$\varphi(x, y) = \sin(\pi x)\sin(\pi y) + \sin(2\pi x)\sin(2\pi y) + 9x + 9y$ (`line 732`). -/
noncomputable def testCase3Potential (x y : ℝ) : ℝ :=
  Real.sin (Real.pi * x) * Real.sin (Real.pi * y) +
    Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) + 9 * x + 9 * y

/-- Horizontal velocity component $V_1(x, y) = -\partial_x \varphi(x, y)$ in Test Case 3. -/
noncomputable def testCase3VelX (x y : ℝ) : ℝ :=
  -deriv (fun t ↦ testCase3Potential t y) x

/-- Vertical velocity component $V_2(x, y) = -\partial_y \varphi(x, y)$ in Test Case 3. -/
noncomputable def testCase3VelY (x y : ℝ) : ℝ :=
  -deriv (fun t ↦ testCase3Potential x t) y

theorem testCase3VelX_eq (x y : ℝ) :
    testCase3VelX x y =
      -(Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
        2 * Real.pi * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) + 9) := by
  rw [testCase3VelX]
  have hd : HasDerivAt (fun t ↦ testCase3Potential t y)
      (Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
        2 * Real.pi * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) + 9) x := by
    have harg1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      simpa [id_def] using (hasDerivAt_id x).const_mul Real.pi
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t) * Real.sin (Real.pi * y))
        (Real.cos (Real.pi * x) * Real.pi * Real.sin (Real.pi * y)) x :=
      ((Real.hasDerivAt_sin _).comp x harg1).mul_const _
    have harg2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa [id_def] using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y))
        (Real.cos (2 * Real.pi * x) * (2 * Real.pi) * Real.sin (2 * Real.pi * y)) x :=
      ((Real.hasDerivAt_sin _).comp x harg2).mul_const _
    have h3 : HasDerivAt (fun t : ℝ ↦ 9 * t) 9 x := by
      simpa [id_def] using (hasDerivAt_id x).const_mul (9 : ℝ)
    have h4 : HasDerivAt (fun _ : ℝ ↦ 9 * y) 0 x := hasDerivAt_const x (9 * y)
    have hfn : (fun t ↦ testCase3Potential t y) =
        fun t ↦ ((Real.sin (Real.pi * t) * Real.sin (Real.pi * y) +
          Real.sin (2 * Real.pi * t) * Real.sin (2 * Real.pi * y)) + 9 * t) + 9 * y := by
      ext t
      rw [testCase3Potential]
    rw [hfn]
    refine (((h1.add h2).add h3).add h4).congr_deriv ?_
    ring
  rw [hd.deriv]

theorem testCase3VelY_eq (x y : ℝ) :
    testCase3VelY x y =
      -(Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y) +
        2 * Real.pi * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) + 9) := by
  rw [testCase3VelY]
  have hd : HasDerivAt (fun t ↦ testCase3Potential x t)
      (Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y) +
        2 * Real.pi * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) + 9) y := by
    have harg1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi y := by
      simpa [id_def] using (hasDerivAt_id y).const_mul Real.pi
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * x) * Real.sin (Real.pi * t))
        (Real.sin (Real.pi * x) * (Real.cos (Real.pi * y) * Real.pi)) y :=
      ((Real.hasDerivAt_sin _).comp y harg1).const_mul _
    have harg2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) y := by
      simpa [id_def] using (hasDerivAt_id y).const_mul (2 * Real.pi)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * t))
        (Real.sin (2 * Real.pi * x) * (Real.cos (2 * Real.pi * y) * (2 * Real.pi))) y :=
      ((Real.hasDerivAt_sin _).comp y harg2).const_mul _
    have h3 : HasDerivAt (fun _ : ℝ ↦ 9 * x) 0 y := hasDerivAt_const y (9 * x)
    have h4 : HasDerivAt (fun t : ℝ ↦ 9 * t) 9 y := by
      simpa [id_def] using (hasDerivAt_id y).const_mul (9 : ℝ)
    have hfn : (fun t ↦ testCase3Potential x t) =
        fun t ↦ ((Real.sin (Real.pi * x) * Real.sin (Real.pi * t) +
          Real.sin (2 * Real.pi * x) * Real.sin (2 * Real.pi * t)) + 9 * x) + 9 * t := by
      ext t
      rw [testCase3Potential]
    rw [hfn]
    refine (((h1.add h2).add h3).add h4).congr_deriv ?_
    ring
  rw [hd.deriv]

private lemma trig_combo_sq_lt_eight (u v θ : ℝ) :
    (Real.cos u * Real.sin θ + 2 * Real.cos v * Real.sin (2 * θ)) ^ 2 < 8 := by
  set s := Real.sin θ
  set c := Real.cos θ
  set a := Real.cos u
  set b := Real.cos v
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hsin2 : Real.sin (2 * θ) = 2 * s * c := Real.sin_two_mul θ
  rw [hsin2]
  have ha : a ^ 2 ≤ 1 := by
    have := abs_le.mp (Real.abs_cos_le_one u)
    nlinarith
  have hb : b ^ 2 ≤ 1 := by
    have := abs_le.mp (Real.abs_cos_le_one v)
    nlinarith
  have hcs : (a + 4 * b * c) ^ 2 ≤ (1 + 4 * |c|) ^ 2 := by
    have habs_a : |a| ≤ 1 := Real.abs_cos_le_one u
    have habs_b : |b| ≤ 1 := Real.abs_cos_le_one v
    have hlin : |a + 4 * b * c| ≤ 1 + 4 * |c| := by
      calc
        |a + 4 * b * c| ≤ |a| + |4 * b * c| := abs_add_le _ _
        _ = |a| + 4 * |b| * |c| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ ≤ 1 + 4 * 1 * |c| := by gcongr
        _ = 1 + 4 * |c| := by ring
    refine sq_le_sq.mpr ?_
    rwa [abs_of_nonneg (by positivity : 0 ≤ 1 + 4 * |c|)]
  set t := |c|
  have ht2 : t ^ 2 = c ^ 2 := sq_abs c
  have hpoly : (1 - t ^ 2) * (1 + 4 * t) ^ 2 < 8 := by
    have hsos : 0 ≤ (4 * t ^ 2 + t - 5 / 2) ^ 2 + (2 * t - 3 / 4) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith [show 8 - (1 - t ^ 2) * (1 + 4 * t) ^ 2 =
      (4 * t ^ 2 + t - 5 / 2) ^ 2 + (2 * t - 3 / 4) ^ 2 + 3 / 16 by ring]
  have hfactor : (a * s + 2 * b * (2 * s * c)) ^ 2 = s ^ 2 * (a + 4 * b * c) ^ 2 := by ring
  rw [hfactor]
  have hs2 : s ^ 2 = 1 - t ^ 2 := by linarith
  rw [hs2]
  have hs_nonneg : 0 ≤ 1 - t ^ 2 := by
    rw [← hs2]
    exact sq_nonneg s
  have hle : (1 - t ^ 2) * (a + 4 * b * c) ^ 2 ≤ (1 - t ^ 2) * (1 + 4 * t) ^ 2 :=
    mul_le_mul_of_nonneg_left hcs hs_nonneg
  linarith

/-- Strict negativity of both velocity components $V_1(x, y) < 0$ and $V_2(x, y) < 0$ everywhere
in Test Case 3 (`line 734`), confirming that `\eqref{eq:HF_pwl_2D_neg}` and
`\eqref{eq:IF_pwl_2D_neg}` are the upwind fluxes throughout $(0, 1)^2$. -/
theorem testCase3VelX_neg (x y : ℝ) : testCase3VelX x y < 0 := by
  rw [testCase3VelX_eq]
  set A := Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
    2 * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y)
  have hA2 : A ^ 2 < 8 := by
    have hA_eq : A = Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
        2 * Real.cos (2 * Real.pi * x) * Real.sin (2 * (Real.pi * y)) := by
      dsimp only [A]
      rw [mul_assoc (2 : ℝ) Real.pi y]
    rw [hA_eq]
    exact trig_combo_sq_lt_eight (Real.pi * x) (2 * Real.pi * x) (Real.pi * y)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
  have hprod2 : (Real.pi * A) ^ 2 < 81 := by
    calc
      (Real.pi * A) ^ 2 = Real.pi ^ 2 * A ^ 2 := by ring
      _ < 3.15 ^ 2 * 8 := by nlinarith [sq_nonneg A]
      _ < 81 := by norm_num
  have hbound : -9 < Real.pi * A := by nlinarith
  have hgoal : Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * y) +
      2 * Real.pi * Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * y) + 9 =
      Real.pi * A + 9 := by
    dsimp only [A]
    ring
  linarith

theorem testCase3VelY_neg (x y : ℝ) : testCase3VelY x y < 0 := by
  rw [testCase3VelY_eq]
  set A := Real.sin (Real.pi * x) * Real.cos (Real.pi * y) +
    2 * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y)
  have hA2 : A ^ 2 < 8 := by
    have hcomm : A = Real.cos (Real.pi * y) * Real.sin (Real.pi * x) +
        2 * Real.cos (2 * Real.pi * y) * Real.sin (2 * (Real.pi * x)) := by
      dsimp only [A]
      rw [mul_assoc (2 : ℝ) Real.pi x]
      ring
    rw [hcomm]
    exact trig_combo_sq_lt_eight (Real.pi * y) (2 * Real.pi * y) (Real.pi * x)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi2 : Real.pi ^ 2 < 3.15 ^ 2 := by nlinarith
  have hprod2 : (Real.pi * A) ^ 2 < 81 := by
    calc
      (Real.pi * A) ^ 2 = Real.pi ^ 2 * A ^ 2 := by ring
      _ < 3.15 ^ 2 * 8 := by nlinarith [sq_nonneg A]
      _ < 81 := by norm_num
  have hbound : -9 < Real.pi * A := by nlinarith
  have hgoal : Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * y) +
      2 * Real.pi * Real.sin (2 * Real.pi * x) * Real.cos (2 * Real.pi * y) + 9 =
      Real.pi * A + 9 := by
    dsimp only [A]
    ring
  linarith

end Papers.arxiv_2204_03425
