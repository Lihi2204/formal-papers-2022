module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sally Zhu, Zhenhao Li, "On the Smoothness
   and Regularity of the Chess Billiard Flow and the Poincar'e Problem", arXiv:2210.13384,
   https://arxiv.org/abs/2210.13384. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TorusSobolev.Fractional
public import Papers.arxiv_2210_13384.DiophantineBound
public import Papers.arxiv_2210_13384.TorusDerivatives

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Poincaré Problem on the Square Torus: PDE, Modewise ODE, and Bounds

Formalization of Sections 2.3 and 3.1–3.2 of Sally Zhu (under the direction of Zhenhao Li),
*On the Smoothness and Regularity of the Chess Billiard Flow and the Poincaré Problem*
(`arXiv:2210.13384v1`, `paper.tex`, lines 156–168 and 238–348):

- Classical periodic solutions to the Poincaré problem (`\ref{eq:1}`) and the modewise ODE system
  (`\ref{eq:3}`), proving that every classical solution satisfies the modewise initial-value problem
  and forces zero spatial mean $\hat{f}(0, 0) = 0$ on the forcing;
- Exact modewise initial-value solution
  $\hat{u}(t, k) = \hat{f}(k)(\cos(\lambda t) - \cos(\omega_k t)) /
  (4\pi^2(-k_2^2 + k_1^2 \lambda^2 + k_2^2 \lambda^2))$, ODE uniqueness, a counterexample showing
  that the particular solution in `\ref{eq:fourierexplicit}` fails $u|_{t=0} = 0$, the coefficient
  upper bounds with exponents $1 + \beta$ and sharp $\beta$ (both
  non-strict for all coefficients and strict for nonzero coefficients $c \ne 0$), and
  strict-inequality/constant-reuse counterexamples.

## Main declarations

- `Papers.arxiv_2210_13384.IsClassicalPoincareSolution`,
  `Papers.arxiv_2210_13384.IsModewisePoincareODE`,
  `Papers.arxiv_2210_13384.IsModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.IsClassicalPoincareSolution.isModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.mFourierCoeff_zero_eq_zero_of_isModewisePoincareODE`: classical PDE and
  modewise ODE formulations, bridge theorem, and zero-mean necessity.
- `Papers.arxiv_2210_13384.poincareFreq`, `Papers.arxiv_2210_13384.poincareIVPMode`,
  `Papers.arxiv_2210_13384.poincareParticularMode`,
  `Papers.arxiv_2210_13384.poincareIVPMode_solves_ode`,
  `Papers.arxiv_2210_13384.eq_poincareIVPMode_of_ode`,
  `Papers.arxiv_2210_13384.eq_poincareIVPMode_of_isModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.counterexample_eq_fourierexplicit_initial`: explicit IVP modes,
  uniqueness, and initial-condition counterexample.
- `Papers.arxiv_2210_13384.norm_poincareIVPMode_le_of_isBetaDiophantineWith`,
  `Papers.arxiv_2210_13384.norm_poincareIVPMode_le`,
  `Papers.arxiv_2210_13384.norm_poincareIVPMode_lt_of_ne_zero`,
  `Papers.arxiv_2210_13384.norm_poincareIVPMode_sharp_le`,
  `Papers.arxiv_2210_13384.norm_poincareIVPMode_sharp_lt_of_ne_zero`,
  `Papers.arxiv_2210_13384.counterexample_prop_bigboundingprop_zero_coeff`,
  `Papers.arxiv_2210_13384.counterexample_prop_bigboundingprop_same_constant`: $1 + \beta$ and
  sharp $\beta$ modewise bounds plus counterexamples.

## Source correspondence

- `paper.tex` (Eqs. `\ref{eq:1}` and `\ref{eq:3}`, lines 159–163,
  238–245): `Papers.arxiv_2210_13384.IsClassicalPoincareSolution`,
  `Papers.arxiv_2210_13384.IsModewisePoincareODE`,
  `Papers.arxiv_2210_13384.IsModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.IsClassicalPoincareSolution.isModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.mFourierCoeff_zero_eq_zero_of_isModewisePoincareODE`.
- `paper.tex` (Eq. `\ref{eq:fourierexplicit}`, lines 247–250):
  `Papers.arxiv_2210_13384.poincareFreq`, `Papers.arxiv_2210_13384.poincareIVPMode`,
  `Papers.arxiv_2210_13384.poincareParticularMode`,
  `Papers.arxiv_2210_13384.poincareIVPMode_solves_ode`,
  `Papers.arxiv_2210_13384.eq_poincareIVPMode_of_ode`,
  `Papers.arxiv_2210_13384.eq_poincareIVPMode_of_isModewisePoincareIVP`,
  `Papers.arxiv_2210_13384.counterexample_eq_fourierexplicit_initial`.
- `paper.tex` (`\label{prop:bigboundingprop}`, lines 260–265,
  338–347): `Papers.arxiv_2210_13384.norm_poincareIVPMode_le_of_isBetaDiophantineWith`,
  `Papers.arxiv_2210_13384.norm_poincareIVPMode_le`,
  `Papers.arxiv_2210_13384.norm_poincareIVPMode_lt_of_ne_zero`,
  `Papers.arxiv_2210_13384.norm_poincareIVPMode_sharp_le`,
  `Papers.arxiv_2210_13384.norm_poincareIVPMode_sharp_lt_of_ne_zero`,
  `Papers.arxiv_2210_13384.counterexample_prop_bigboundingprop_zero_coeff`,
  `Papers.arxiv_2210_13384.counterexample_prop_bigboundingprop_same_constant`.

## Formalization Notes

1. Equation `\ref{eq:fourierexplicit}` (`paper.tex` lines 247–250) writes only the particular
   oscillating term $\hat{f}(k)\cos(\lambda t) / (4\pi^2 P(\lambda; k))$, omitting the homogeneous
   mode $-\hat{f}(k)\cos(\omega_k t) / (4\pi^2 P(\lambda; k))$ needed to satisfy $u|_{t=0} = 0$
   (`counterexample_eq_fourierexplicit_initial`), and also requires $\hat{f}(0, 0) = 0$
   (`mFourierCoeff_zero_eq_zero_of_isModewisePoincareODE`).
2. Proposition 3.3 (`\label{prop:bigboundingprop}`, `paper.tex` lines 260–265) states a strict
   inequality $|\hat{u}(t, k)| < |\hat{f}(k)| C (\sqrt{1 + k_1^2 + k_2^2})^{1+\beta}$ without
   assuming $\hat{f}(k) \ne 0$, which fails at $\hat{f}(k) = 0$
   (`counterexample_prop_bigboundingprop_zero_coeff`), and reuses the Diophantine constant $C$
   verbatim (`counterexample_prop_bigboundingprop_same_constant`). When $\hat{f}(k) \ne 0$, strict
   inequality holds after adjusting the constant (`norm_poincareIVPMode_lt_of_ne_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_13384

open Complex Filter MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff Real

/-! ### 1. Classical Poincaré PDE and Modewise ODE System -/

section PdeAndModewiseODE

/-- Classical periodic solution `u : ℝ → UnitAddTorus (Fin 2) → ℂ` of the Poincaré problem
$(\partial_t^2 \Delta + \partial_{x_2}^2) u = f(x) \cos(\lambda t)$ with zero initial data
$u|_{t=0} = \partial_t u|_{t=0} = 0$. -/
structure IsClassicalPoincareSolution (f : UnitAddTorus (Fin 2) → ℂ) (lam : ℝ)
    (u : ℝ → UnitAddTorus (Fin 2) → ℂ) : Prop where
  /-- At every time `t`, the spatial periodic lift is `C^2`. -/
  contDiff_spatial :
    ∀ t : ℝ, ContDiff ℝ 2 fun x : Fin 2 → ℝ ↦ u t fun j ↦ (x j : UnitAddCircle)
  /-- Joint spacetime continuity of `u`. -/
  continuous_u : Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ u p.1 p.2
  /-- Pointwise time differentiability of `u`. -/
  differentiable_t : ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)), DifferentiableAt ℝ (fun s ↦ u s z) t
  /-- Joint spacetime continuity of $\partial_t u$. -/
  continuous_dt :
    Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ deriv (fun s ↦ u s p.2) p.1
  /-- Pointwise second-order time differentiability of `u`. -/
  differentiable_dt_t :
    ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)),
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r z) s) t
  /-- Joint spacetime continuity of $\partial_t^2 u$. -/
  continuous_dtt :
    Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦
      deriv (fun s ↦ deriv (fun r ↦ u r p.2) s) p.1
  /-- Joint spacetime continuity of $\Delta u$. -/
  continuous_lap :
    Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ torusLaplacian (u p.1) p.2
  /-- Pointwise time differentiability of $\Delta u$. -/
  differentiable_lap_t :
    ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)), DifferentiableAt ℝ (fun s ↦ torusLaplacian (u s) z) t
  /-- Joint spacetime continuity of $\partial_t \Delta u$. -/
  continuous_dt_lap :
    Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦
      deriv (fun s ↦ torusLaplacian (u s) p.2) p.1
  /-- Pointwise second-order time differentiability of $\Delta u$. -/
  differentiable_dt_lap_t :
    ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)),
      DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t
  /-- Joint spacetime continuity of $\partial_t^2 \Delta u$. -/
  continuous_dtt_lap :
    Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦
      deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) p.2) s) p.1
  /-- Pointwise PDE $(\partial_t^2 \Delta + \partial_{x_2}^2) u = f(x) \cos(\lambda t)$. -/
  pde :
    ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)),
      deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t +
          torusPartialSq 1 (u t) z =
        f z * (Real.cos (lam * t) : ℂ)
  /-- Initial position $u|_{t=0} = 0$. -/
  init_val : ∀ z : UnitAddTorus (Fin 2), u 0 z = 0
  /-- Initial velocity $\partial_t u|_{t=0} = 0$. -/
  init_deriv : ∀ z : UnitAddTorus (Fin 2), deriv (fun s ↦ u s z) 0 = 0

/-- Modewise Poincaré ordinary differential equation
$-4\pi^2 ((k_1^2 + k_2^2) \partial_t^2 \hat{u}(t, k) + k_2^2 \hat{u}(t, k)) =
\hat{f}(k) \cos(\lambda t)$ for each wavevector `k : Fin 2 → ℤ`. -/
structure IsModewisePoincareODE (f : UnitAddTorus (Fin 2) → ℂ) (lam : ℝ)
    (u : ℝ → UnitAddTorus (Fin 2) → ℂ) : Prop where
  /-- Time differentiability of each Fourier mode $\hat{u}(\cdot, k)$. -/
  differentiable : ∀ k : Fin 2 → ℤ, Differentiable ℝ fun t : ℝ ↦ mFourierCoeff (u t) k
  /-- Second-order time differentiability of each Fourier mode $\hat{u}(\cdot, k)$. -/
  differentiable_deriv :
    ∀ k : Fin 2 → ℤ, Differentiable ℝ (deriv fun t : ℝ ↦ mFourierCoeff (u t) k)
  /-- Modewise ODE identity for every wavevector `k` and time `t`. -/
  ode :
    ∀ (k : Fin 2 → ℤ) (t : ℝ),
      -4 * (Real.pi : ℂ) ^ 2 *
          ((((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
              deriv (deriv fun s : ℝ ↦ mFourierCoeff (u s) k) t) +
            (k 1 : ℂ) ^ 2 * mFourierCoeff (u t) k) =
        mFourierCoeff f k * (Real.cos (lam * t) : ℂ)

/-- Modewise Poincaré initial-value problem: `IsModewisePoincareODE` together with zero initial
position and velocity for every Fourier mode. -/
structure IsModewisePoincareIVP (f : UnitAddTorus (Fin 2) → ℂ) (lam : ℝ)
    (u : ℝ → UnitAddTorus (Fin 2) → ℂ) : Prop where
  /-- Modewise ODE satisfaction. -/
  toODE : IsModewisePoincareODE f lam u
  /-- Zero initial Fourier coefficients at `t = 0`. -/
  init_val : ∀ k : Fin 2 → ℤ, mFourierCoeff (u 0) k = 0
  /-- Zero initial time derivatives of Fourier coefficients at `t = 0`. -/
  init_deriv : ∀ k : Fin 2 → ℤ, deriv (fun t : ℝ ↦ mFourierCoeff (u t) k) 0 = 0

private lemma hasDerivAt_mFourierCoeff_of_continuous {v : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hv_cont : Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ v p.1 p.2)
    (hv_diff : ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)), DifferentiableAt ℝ (fun s ↦ v s z) t)
    (hvt_cont :
      Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ deriv (fun s ↦ v s p.2) p.1)
    (k : Fin 2 → ℤ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mFourierCoeff (v t) k)
      (mFourierCoeff (fun z ↦ deriv (fun s ↦ v s z) t₀) k) t₀ := by
  let K : Set (ℝ × UnitAddTorus (Fin 2)) :=
    Metric.closedBall t₀ 1 ×ˢ (Set.univ : Set (UnitAddTorus (Fin 2)))
  have hK_compact : IsCompact K := (isCompact_closedBall t₀ 1).prod isCompact_univ
  have hK_ne : K.Nonempty := ⟨(t₀, 0), Metric.mem_closedBall_self zero_le_one, Set.mem_univ _⟩
  obtain ⟨⟨tM, zM⟩, -, hM⟩ :=
    hK_compact.exists_isMaxOn hK_ne hvt_cont.norm.continuousOn
  set M : ℝ := ‖deriv (fun s ↦ v s zM) tM‖
  have hbound :
      ∀ z : UnitAddTorus (Fin 2), ∀ t ∈ Metric.ball t₀ 1,
        ‖mFourier (-k) z • deriv (fun s ↦ v s z) t‖ ≤ M := by
    intro z t ht
    rw [norm_smul, UnitAddTorus.norm_mFourier_apply, one_mul]
    have hmem : (t, z) ∈ K := ⟨Metric.ball_subset_closedBall ht, Set.mem_univ _⟩
    exact hM hmem
  have hF_meas :
      ∀ᶠ t in 𝓝 t₀,
        AEStronglyMeasurable (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-k) z • v t z) volume :=
    Eventually.of_forall fun t ↦
      ((mFourier (-k)).continuous.smul
        (hv_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hF_int :
      Integrable (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-k) z • v t₀ z) volume :=
    ((mFourier (-k)).continuous.smul
      (hv_cont.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hF'_meas :
      AEStronglyMeasurable
        (fun z : UnitAddTorus (Fin 2) ↦ mFourier (-k) z • deriv (fun s ↦ v s z) t₀) volume :=
    ((mFourier (-k)).continuous.smul
      (hvt_cont.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have hderiv :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun (t : ℝ) (z : UnitAddTorus (Fin 2)) ↦ mFourier (-k) z • v t z)
      (F' := fun (t : ℝ) (z : UnitAddTorus (Fin 2)) ↦
        mFourier (-k) z • deriv (fun s ↦ v s z) t)
      (bound := fun _ ↦ M) (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
      hF_meas hF_int hF'_meas
      (Eventually.of_forall fun z t ht ↦ hbound z t ht)
      (integrable_const M)
      (Eventually.of_forall fun z t _ ↦ (hv_diff t z).hasDerivAt.const_smul (mFourier (-k) z))
  simpa only [← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume] using hderiv.2

private lemma hasDerivAt2_mFourierCoeff_of_continuous {v : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hv_cont : Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ v p.1 p.2)
    (hv_diff : ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)), DifferentiableAt ℝ (fun s ↦ v s z) t)
    (hvt_cont :
      Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦ deriv (fun s ↦ v s p.2) p.1)
    (hvt_diff :
      ∀ (t : ℝ) (z : UnitAddTorus (Fin 2)),
        DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ v r z) s) t)
    (hvtt_cont :
      Continuous fun p : ℝ × UnitAddTorus (Fin 2) ↦
        deriv (fun s ↦ deriv (fun r ↦ v r p.2) s) p.1)
    (k : Fin 2 → ℤ) (t : ℝ) :
    HasDerivAt (deriv fun s : ℝ ↦ mFourierCoeff (v s) k)
      (mFourierCoeff (fun z ↦ deriv (fun s ↦ deriv (fun r ↦ v r z) s) t) k) t := by
  have hfun : (deriv fun s : ℝ ↦ mFourierCoeff (v s) k) =
      fun s ↦ mFourierCoeff (fun z ↦ deriv (fun r ↦ v r z) s) k :=
    funext fun s ↦ (hasDerivAt_mFourierCoeff_of_continuous hv_cont hv_diff hvt_cont k s).deriv
  rw [hfun]
  exact hasDerivAt_mFourierCoeff_of_continuous hvt_cont hvt_diff hvtt_cont k t

/-- Every classical solution of the Poincaré problem satisfies the modewise initial-value
problem. -/
theorem IsClassicalPoincareSolution.isModewisePoincareIVP
    {f : UnitAddTorus (Fin 2) → ℂ} {lam : ℝ} {u : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hu : IsClassicalPoincareSolution f lam u) : IsModewisePoincareIVP f lam u := by
  have hu_deriv1 : ∀ (k : Fin 2 → ℤ) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ mFourierCoeff (u s) k)
        (mFourierCoeff (fun z ↦ deriv (fun r ↦ u r z) t) k) t :=
    hasDerivAt_mFourierCoeff_of_continuous hu.continuous_u hu.differentiable_t hu.continuous_dt
  have hu_diff : ∀ k : Fin 2 → ℤ, Differentiable ℝ fun t : ℝ ↦ mFourierCoeff (u t) k :=
    fun k t ↦ (hu_deriv1 k t).differentiableAt
  have hu_deriv_eq : ∀ (k : Fin 2 → ℤ) (t : ℝ),
      deriv (fun s : ℝ ↦ mFourierCoeff (u s) k) t =
        mFourierCoeff (fun z ↦ deriv (fun r ↦ u r z) t) k := fun k t ↦ (hu_deriv1 k t).deriv
  have hu_deriv2 : ∀ (k : Fin 2 → ℤ) (t : ℝ),
      HasDerivAt (deriv fun s : ℝ ↦ mFourierCoeff (u s) k)
        (mFourierCoeff (fun z ↦ deriv (fun s ↦ deriv (fun r ↦ u r z) s) t) k) t :=
    hasDerivAt2_mFourierCoeff_of_continuous hu.continuous_u hu.differentiable_t hu.continuous_dt
      hu.differentiable_dt_t hu.continuous_dtt
  have hu_diff_deriv : ∀ k : Fin 2 → ℤ,
      Differentiable ℝ (deriv fun t : ℝ ↦ mFourierCoeff (u t) k) :=
    fun k t ↦ (hu_deriv2 k t).differentiableAt
  have hlap_deriv2 : ∀ (k : Fin 2 → ℤ) (t : ℝ),
      HasDerivAt (deriv fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k)
        (mFourierCoeff (fun z ↦ deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t) k)
        t :=
    hasDerivAt2_mFourierCoeff_of_continuous hu.continuous_lap hu.differentiable_lap_t
      hu.continuous_dt_lap hu.differentiable_dt_lap_t hu.continuous_dtt_lap
  have hode : ∀ (k : Fin 2 → ℤ) (t : ℝ),
      -4 * (Real.pi : ℂ) ^ 2 *
          ((((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
              deriv (deriv fun s : ℝ ↦ mFourierCoeff (u s) k) t) +
            (k 1 : ℂ) ^ 2 * mFourierCoeff (u t) k) =
        mFourierCoeff f k * (Real.cos (lam * t) : ℂ) := by
    intro k t
    have hpde_t :
        (fun z ↦ deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t) +
          torusPartialSq 1 (u t) = fun z ↦ f z * (Real.cos (lam * t) : ℂ) := by
      funext z
      exact hu.pde t z
    have hdtt_cont : Continuous fun z : UnitAddTorus (Fin 2) ↦
        deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t :=
      hu.continuous_dtt_lap.comp (continuous_const.prodMk continuous_id)
    have hps_cont : Continuous (torusPartialSq 1 (u t)) :=
      continuous_torusPartialSq 1 (hu.contDiff_spatial t)
    have hcoeff_eq := congrArg (fun g : UnitAddTorus (Fin 2) → ℂ ↦ mFourierCoeff g k) hpde_t
    have h0_int : Integrable (fun z : UnitAddTorus (Fin 2) ↦
        deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t) volume :=
      hdtt_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h1_int : Integrable (torusPartialSq 1 (u t)) volume :=
      hps_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [UnitAddTorus.mFourierCoeff_add h0_int h1_int k,
      mFourierCoeff_torusPartialSq 1 (hu.contDiff_spatial t) k] at hcoeff_eq
    have hrhs_eq : mFourierCoeff (fun z : UnitAddTorus (Fin 2) ↦
        f z * (Real.cos (lam * t) : ℂ)) k = mFourierCoeff f k * (Real.cos (lam * t) : ℂ) := by
      have hsm : (fun z : UnitAddTorus (Fin 2) ↦ f z * (Real.cos (lam * t) : ℂ)) =
          (Real.cos (lam * t) : ℂ) • f := by
        funext z
        simp [smul_eq_mul, mul_comm]
      rw [hsm, UnitAddTorus.mFourierCoeff_smul, smul_eq_mul, mul_comm]
    rw [hrhs_eq] at hcoeff_eq
    set c_k : ℂ := -4 * (Real.pi : ℂ) ^ 2 * ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2)
    have hlap_mode : (fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k) =
        fun s ↦ c_k * mFourierCoeff (u s) k := by
      funext s
      exact mFourierCoeff_torusLaplacian (hu.contDiff_spatial s) k
    have hd1 : (deriv fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k) =
        fun s ↦ c_k * deriv (fun r ↦ mFourierCoeff (u r) k) s := by
      funext s
      rw [hlap_mode]
      exact (HasDerivAt.const_mul c_k (hu_deriv1 k s)).deriv.trans
        (congrArg (c_k * ·) (hu_deriv_eq k s).symm)
    have hd2 : deriv (deriv fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k) t =
        c_k * deriv (deriv fun s : ℝ ↦ mFourierCoeff (u s) k) t := by
      rw [hd1]
      exact (HasDerivAt.const_mul c_k (hu_deriv2 k t)).deriv.trans
        (congrArg (c_k * ·) (hu_deriv2 k t).deriv.symm)
    have h2 : deriv (deriv fun s : ℝ ↦ mFourierCoeff (torusLaplacian (u s)) k) t =
        mFourierCoeff (fun z ↦ deriv (fun s ↦ deriv (fun r ↦ torusLaplacian (u r) z) s) t) k :=
      (hlap_deriv2 k t).deriv
    rw [← h2, hd2] at hcoeff_eq
    rw [← hcoeff_eq]
    dsimp only [c_k]
    ring
  have hinit0 : ∀ k : Fin 2 → ℤ, mFourierCoeff (u 0) k = 0 := by
    intro k
    have hu0 : u 0 = 0 := funext hu.init_val
    rw [hu0, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp
  have hinit1 : ∀ k : Fin 2 → ℤ, deriv (fun t : ℝ ↦ mFourierCoeff (u t) k) 0 = 0 := by
    intro k
    rw [hu_deriv_eq k 0]
    have hud0 : (fun z ↦ deriv (fun r ↦ u r z) 0) = 0 := funext hu.init_deriv
    rw [hud0, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp
  exact ⟨⟨hu_diff, hu_diff_deriv, hode⟩, hinit0, hinit1⟩

/-- Any solution of the modewise Poincaré ODE forces the zero spatial mode $\hat{f}(0, 0)$ of the
forcing function to vanish. -/
theorem mFourierCoeff_zero_eq_zero_of_isModewisePoincareODE
    {f : UnitAddTorus (Fin 2) → ℂ} {lam : ℝ} {u : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hu : IsModewisePoincareODE f lam u) : mFourierCoeff f 0 = 0 := by
  have h0 := hu.ode 0 0
  simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, zero_mul, mul_zero, Real.cos_zero, Complex.ofReal_one, mul_one] at h0
  exact h0.symm

/-- Every classical solution of the Poincaré problem forces $\hat{f}(0, 0) = 0$. -/
theorem IsClassicalPoincareSolution.mFourierCoeff_zero_eq_zero
    {f : UnitAddTorus (Fin 2) → ℂ} {lam : ℝ} {u : ℝ → UnitAddTorus (Fin 2) → ℂ}
    (hu : IsClassicalPoincareSolution f lam u) : mFourierCoeff f 0 = 0 :=
  mFourierCoeff_zero_eq_zero_of_isModewisePoincareODE hu.isModewisePoincareIVP.toODE

end PdeAndModewiseODE

/-! ### 3. Explicit Modewise Solution, Uniqueness, and Coefficient Bounds -/

section ExplicitModesAndBounds

/-- Natural oscillation frequency $\omega_k = |k_2| / \sqrt{k_1^2 + k_2^2}$ of the modewise
Poincaré ODE for wavevector `(k₁, k₂) ∈ ℤ × ℤ`. -/
def poincareFreq (k₁ k₂ : ℤ) : ℝ :=
  |(k₂ : ℝ)| / Real.sqrt ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2)

/-- Definitional formula for `Papers.arxiv_2210_13384.poincareFreq`. -/
lemma poincareFreq_def (k₁ k₂ : ℤ) :
    poincareFreq k₁ k₂ = |(k₂ : ℝ)| / Real.sqrt ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) := rfl

/-- Nonnegativity of `Papers.arxiv_2210_13384.poincareFreq`. -/
lemma poincareFreq_nonneg (k₁ k₂ : ℤ) : 0 ≤ poincareFreq k₁ k₂ := by
  rw [poincareFreq_def]
  positivity

/-- Upper bound `poincareFreq k₁ k₂ ≤ 1`. -/
lemma poincareFreq_le_one (k₁ k₂ : ℤ) : poincareFreq k₁ k₂ ≤ 1 := by
  rw [poincareFreq_def]
  rcases eq_or_ne ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) 0 with h0 | hne
  · have hk₂ : (k₂ : ℝ) = 0 := by nlinarith [sq_nonneg (k₁ : ℝ), sq_nonneg (k₂ : ℝ)]
    simp [hk₂]
  · have hpos : 0 < Real.sqrt ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) :=
      Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) hne.symm)
    rw [div_le_one hpos]
    calc |(k₂ : ℝ)| = Real.sqrt ((k₂ : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Frequency identity $(k_1^2 + k_2^2) \omega_k^2 = k_2^2$. -/
lemma poincareFreq_sq_mul (k₁ k₂ : ℤ) :
    ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) * poincareFreq k₁ k₂ ^ 2 = (k₂ : ℝ) ^ 2 := by
  rw [poincareFreq_def]
  rcases eq_or_ne ((k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2) 0 with h0 | hne
  · have hk₂ : (k₂ : ℝ) = 0 := by nlinarith [sq_nonneg (k₁ : ℝ), sq_nonneg (k₂ : ℝ)]
    rw [h0, hk₂]; simp
  · have hnn : 0 ≤ (k₁ : ℝ) ^ 2 + (k₂ : ℝ) ^ 2 := by positivity
    rw [div_pow, sq_abs, Real.sq_sqrt hnn]
    field_simp [hne]

/-- Modewise solution of the Poincaré initial-value problem with zero initial value and derivative:
$\hat{f}(k)(\cos(\lambda t) - \cos(\omega_k t)) /
(4\pi^2 (-k_2^2 + k_1^2 \lambda^2 + k_2^2 \lambda^2))$. -/
def poincareIVPMode (c : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) : ℂ :=
  c * ((Real.cos (lam * t) - Real.cos (poincareFreq (k 0) (k 1) * t) : ℝ) : ℂ) /
    ((4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1) : ℝ) : ℂ)

/-- Definitional formula for `Papers.arxiv_2210_13384.poincareIVPMode`. -/
lemma poincareIVPMode_def (c : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) :
    poincareIVPMode c lam k t =
      c * ((Real.cos (lam * t) - Real.cos (poincareFreq (k 0) (k 1) * t) : ℝ) : ℂ) /
        ((4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1) : ℝ) : ℂ) := rfl

/-- Particular oscillating mode $\hat{f}(k)\cos(\lambda t) / (4\pi^2 (-k_2^2 + k_1^2 \lambda^2 +
k_2^2 \lambda^2))$. -/
def poincareParticularMode (c : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) : ℂ :=
  c * (Real.cos (lam * t) : ℂ) /
    ((4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1) : ℝ) : ℂ)

/-- Definitional formula for `Papers.arxiv_2210_13384.poincareParticularMode`. -/
lemma poincareParticularMode_def (c : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) :
    poincareParticularMode c lam k t =
      c * (Real.cos (lam * t) : ℂ) /
        ((4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1) : ℝ) : ℂ) := rfl

/-- At mode `k = 0`, `poincareIVPMode` vanishes identically. -/
@[simp, grind =]
lemma poincareIVPMode_zero_mode (c : ℂ) (lam t : ℝ) : poincareIVPMode c lam 0 t = 0 := by
  simp [poincareIVPMode_def, poincareSymbol_zero_right]

/-- At initial time `t = 0`, `poincareIVPMode` vanishes. -/
@[simp, grind =]
lemma poincareIVPMode_zero_time (c : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) :
    poincareIVPMode c lam k 0 = 0 := by
  simp [poincareIVPMode_def]

/-- When `c = 0`, `poincareIVPMode` vanishes. -/
@[simp, grind =]
lemma poincareIVPMode_zero_coeff (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) :
    poincareIVPMode 0 lam k t = 0 := by
  simp [poincareIVPMode_def]

/-- Additivity of `poincareIVPMode` in the forcing coefficient `c`. -/
lemma poincareIVPMode_add (c₁ c₂ : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) :
    poincareIVPMode (c₁ + c₂) lam k t =
      poincareIVPMode c₁ lam k t + poincareIVPMode c₂ lam k t := by
  simp only [poincareIVPMode_def]
  ring

/-- Complex linearity of `poincareIVPMode` in the forcing coefficient `c`. -/
lemma poincareIVPMode_smul (a c : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) :
    poincareIVPMode (a * c) lam k t = a * poincareIVPMode c lam k t := by
  simp only [poincareIVPMode_def]
  ring

private lemma hasDerivAt_cos_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (a * s)) (-a * Real.sin (a * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  exact ((Real.hasDerivAt_cos (a * t)).comp t h1).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (a * Real.cos (a * t)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul a
  exact ((Real.hasDerivAt_sin (a * t)).comp t h1).congr_deriv (by ring)

/-- Whenever `poincareSymbol lam (k 0) (k 1) ≠ 0`, `poincareIVPMode c lam k` is twice
differentiable in `t`, satisfies zero initial position and velocity, and solves the modewise
Poincaré ODE. -/
theorem poincareIVPMode_solves_ode (c : ℂ) {lam : ℝ} {k : Fin 2 → ℤ}
    (hsym : poincareSymbol lam (k 0) (k 1) ≠ 0) :
    Differentiable ℝ (poincareIVPMode c lam k) ∧
      Differentiable ℝ (deriv (poincareIVPMode c lam k)) ∧
      poincareIVPMode c lam k 0 = 0 ∧
      deriv (poincareIVPMode c lam k) 0 = 0 ∧
      ∀ t : ℝ,
        -4 * (Real.pi : ℂ) ^ 2 *
            ((((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
                deriv (deriv (poincareIVPMode c lam k)) t) +
              (k 1 : ℂ) ^ 2 * poincareIVPMode c lam k t) =
          c * (Real.cos (lam * t) : ℂ) := by
  set freq : ℝ := poincareFreq (k 0) (k 1)
  set D : ℂ := ((4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1) : ℝ) : ℂ)
  have hD_ne : D ≠ 0 := by
    dsimp only [D]
    exact Complex.ofReal_ne_zero.2 (mul_ne_zero (by positivity) hsym)
  have hd1 : ∀ t : ℝ,
      HasDerivAt (poincareIVPMode c lam k)
        (c / D * ((-lam * Real.sin (lam * t) + freq * Real.sin (freq * t) : ℝ) : ℂ)) t := by
    intro t
    have hsub : HasDerivAt (fun s : ℝ ↦ Real.cos (lam * s) - Real.cos (freq * s))
        (-lam * Real.sin (lam * t) - -freq * Real.sin (freq * t)) t :=
      (hasDerivAt_cos_mul lam t).sub (hasDerivAt_cos_mul freq t)
    have hsub' : HasDerivAt (fun s : ℝ ↦ Real.cos (lam * s) - Real.cos (freq * s))
        (-lam * Real.sin (lam * t) + freq * Real.sin (freq * t)) t :=
      hsub.congr_deriv (by ring)
    have hc := (hsub'.ofReal_comp).const_mul (c / D)
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    rw [poincareIVPMode_def]
    dsimp only [D, freq]
    ring
  have hd1_eq : deriv (poincareIVPMode c lam k) =
      fun t : ℝ ↦ c / D * ((-lam * Real.sin (lam * t) + freq * Real.sin (freq * t) : ℝ) : ℂ) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ,
      HasDerivAt (deriv (poincareIVPMode c lam k))
        (c / D * ((-lam ^ 2 * Real.cos (lam * t) + freq ^ 2 * Real.cos (freq * t) : ℝ) : ℂ)) t := by
    intro t
    rw [hd1_eq]
    have hsub : HasDerivAt (fun s : ℝ ↦ -lam * Real.sin (lam * s) + freq * Real.sin (freq * s))
        (-lam * (lam * Real.cos (lam * t)) + freq * (freq * Real.cos (freq * t))) t :=
      ((hasDerivAt_sin_mul lam t).const_mul (-lam)).add ((hasDerivAt_sin_mul freq t).const_mul freq)
    have hsub' : HasDerivAt (fun s : ℝ ↦ -lam * Real.sin (lam * s) + freq * Real.sin (freq * s))
        (-lam ^ 2 * Real.cos (lam * t) + freq ^ 2 * Real.cos (freq * t)) t :=
      hsub.congr_deriv (by ring)
    exact (hsub'.ofReal_comp).const_mul (c / D)
  refine ⟨fun t ↦ (hd1 t).differentiableAt, fun t ↦ (hd2 t).differentiableAt,
    poincareIVPMode_zero_time c lam k, ?_, fun t ↦ ?_⟩
  · rw [hd1_eq]
    simp
  · rw [(hd2 t).deriv, poincareIVPMode_def]
    have hfreq : ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * (freq : ℂ) ^ 2 = (k 1 : ℂ) ^ 2 := by
      exact_mod_cast poincareFreq_sq_mul (k 0) (k 1)
    have hD_eq : -4 * (Real.pi : ℂ) ^ 2 * ((k 1 : ℂ) ^ 2 -
        ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * (lam : ℂ) ^ 2) = D := by
      dsimp only [D]; rw [poincareSymbol_def]; push_cast; ring
    calc -4 * (Real.pi : ℂ) ^ 2 *
          ((((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
              (c / D * ((-lam ^ 2 * Real.cos (lam * t) +
                freq ^ 2 * Real.cos (freq * t) : ℝ) : ℂ))) +
            (k 1 : ℂ) ^ 2 *
              (c * ((Real.cos (lam * t) - Real.cos (freq * t) : ℝ) : ℂ) / D))
        = (c / D) * (((((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * (freq : ℂ) ^ 2 - (k 1 : ℂ) ^ 2) *
              (-4 * (Real.pi : ℂ) ^ 2 * (Real.cos (freq * t) : ℂ))) +
            (-4 * (Real.pi : ℂ) ^ 2 * ((k 1 : ℂ) ^ 2 -
              ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * (lam : ℂ) ^ 2)) *
              (Real.cos (lam * t) : ℂ)) := by
            push_cast; ring
      _ = (c / D) * (D * (Real.cos (lam * t) : ℂ)) := by
            rw [hfreq, sub_self, zero_mul, zero_add, hD_eq]
      _ = c * (Real.cos (lam * t) : ℂ) := by field_simp [hD_ne]

private lemma eq_zero_of_homog_harmonic_ivp {freq : ℝ} {g : ℝ → ℝ}
    (hg1 : Differentiable ℝ g) (hg2 : Differentiable ℝ (deriv g))
    (hg0 : g 0 = 0) (hg'0 : deriv g 0 = 0)
    (hode : ∀ t : ℝ, deriv (deriv g) t + freq ^ 2 * g t = 0) :
    ∀ t : ℝ, g t = 0 := by
  let E : ℝ → ℝ := fun t ↦ (deriv g t) ^ 2 + freq ^ 2 * (g t) ^ 2
  have hE_deriv : ∀ t : ℝ, deriv E t = 0 := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ (deriv g s) ^ 2) (2 * deriv g t * deriv (deriv g) t) t :=
      ((hg2 t).hasDerivAt.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s ↦ freq ^ 2 * (g s) ^ 2) (2 * (freq ^ 2 * g t) * deriv g t) t :=
      (((hg1 t).hasDerivAt.pow 2).const_mul (freq ^ 2)).congr_deriv (by ring)
    have hE : HasDerivAt E (2 * deriv g t * (deriv (deriv g) t + freq ^ 2 * g t)) t :=
      (h1.add h2).congr_deriv (by ring)
    rw [hode t, mul_zero] at hE; exact hE.deriv
  have hE_const : ∀ t : ℝ, E t = E 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ ((hg2 s).pow 2).add (((hg1 s).pow 2).const_mul (freq ^ 2)))
      hE_deriv t 0
  have hE_zero : ∀ t : ℝ, (deriv g t) ^ 2 + freq ^ 2 * (g t) ^ 2 = 0 := fun t ↦ by
    simpa [E, hg0, hg'0] using hE_const t
  rcases eq_or_ne freq 0 with rfl | hfreq
  · intro t; rw [← hg0]
    exact is_const_of_deriv_eq_zero hg1
      (fun s ↦ by simpa using hE_zero s) t 0
  · intro t
    have h := hE_zero t
    have hmul : freq ^ 2 * (g t) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (deriv g t)])
        (mul_nonneg (sq_nonneg freq) (sq_nonneg (g t)))
    rcases mul_eq_zero.1 hmul with hfreq2 | hg2'
    · exact absurd (sq_eq_zero_iff.1 hfreq2) hfreq
    · exact sq_eq_zero_iff.1 hg2'

private lemma eq_zero_of_clm_homog_harmonic_ivp (L : ℂ →L[ℝ] ℝ) {freq : ℝ} {z : ℝ → ℂ}
    (hz1 : Differentiable ℝ z) (hz2 : Differentiable ℝ (deriv z))
    (hz0 : z 0 = 0) (hz'0 : deriv z 0 = 0)
    (hz_ode : ∀ t : ℝ, deriv (deriv z) t + ((freq : ℝ) : ℂ) ^ 2 * z t = 0) :
    ∀ t : ℝ, L (z t) = 0 := by
  have hd1 : deriv (fun t ↦ L (z t)) = fun t ↦ L (deriv z t) := funext fun t ↦
    (L.hasFDerivAt.comp_hasDerivAt t (hz1 t).hasDerivAt).deriv
  refine eq_zero_of_homog_harmonic_ivp (freq := freq) (L.differentiable.comp hz1)
    (by rw [hd1]; exact L.differentiable.comp hz2) (by simp [hz0])
    (by rw [congrFun hd1 0, hz'0, map_zero]) fun t ↦ ?_
  have hd2 : deriv (deriv fun s ↦ L (z s)) t = L (deriv (deriv z) t) := by
    rw [hd1]
    exact (L.hasFDerivAt.comp_hasDerivAt t (hz2 t).hasDerivAt).deriv
  rw [hd2]
  have h := congrArg L (hz_ode t)
  rw [map_add, map_zero, ← Complex.ofReal_pow, ← Complex.real_smul, map_smul, smul_eq_mul] at h
  exact h

/-- Uniqueness for the modewise Poincaré ODE with zero initial position and velocity when
`k ≠ 0` and `poincareSymbol lam (k 0) (k 1) ≠ 0`. -/
theorem eq_poincareIVPMode_of_ode {c : ℂ} {lam : ℝ} {k : Fin 2 → ℤ} (hk : k ≠ 0)
    (hsym : poincareSymbol lam (k 0) (k 1) ≠ 0) {y : ℝ → ℂ}
    (hy1 : Differentiable ℝ y) (hy2 : Differentiable ℝ (deriv y))
    (hy0 : y 0 = 0) (hy'0 : deriv y 0 = 0)
    (hy_ode : ∀ t : ℝ,
      -4 * (Real.pi : ℂ) ^ 2 *
          ((((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * deriv (deriv y) t) +
            (k 1 : ℂ) ^ 2 * y t) =
        c * (Real.cos (lam * t) : ℂ)) :
    ∀ t : ℝ, y t = poincareIVPMode c lam k t := by
  obtain ⟨hu1, hu2, hu0, hu'0, hu_ode⟩ := poincareIVPMode_solves_ode c hsym
  let z : ℝ → ℂ := fun t ↦ y t - poincareIVPMode c lam k t
  have hz1 : Differentiable ℝ z := hy1.sub hu1
  have hdz_eq : deriv z = fun t ↦ deriv y t - deriv (poincareIVPMode c lam k) t := by
    funext t
    exact deriv_sub (hy1 t) (hu1 t)
  have hz2 : Differentiable ℝ (deriv z) := by
    rw [hdz_eq]
    exact hy2.sub hu2
  have hz0 : z 0 = 0 := by simp [z, hy0, hu0]
  have hz'0 : deriv z 0 = 0 := by simp [hdz_eq, hy'0, hu'0]
  have hksq_pos : 0 < (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
    have hk_ne : k 0 ≠ 0 ∨ k 1 ≠ 0 := by
      by_contra! h
      exact hk (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases hk_ne with h0 | h1
    · have : 0 < (k 0 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.2 h0)
      linarith [sq_nonneg (k 1 : ℝ)]
    · have : 0 < (k 1 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.2 h1)
      linarith [sq_nonneg (k 0 : ℝ)]
  have hksqC_ne : ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hksq_pos.ne'
  have hz_ode : ∀ t : ℝ,
      deriv (deriv z) t + ((poincareFreq (k 0) (k 1) : ℝ) : ℂ) ^ 2 * z t = 0 := by
    intro t
    have hddz : deriv (deriv z) t =
        deriv (deriv y) t - deriv (deriv (poincareIVPMode c lam k)) t := by
      rw [hdz_eq]
      exact deriv_sub (hy2 t) (hu2 t)
    have hdiff_eq := congrArg₂ (· - ·) (hy_ode t) (hu_ode t)
    rw [sub_self] at hdiff_eq
    have hpi_ne : (-4 * (Real.pi : ℂ) ^ 2) ≠ 0 := by
      refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
      exact Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have hcomb : ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * deriv (deriv z) t + (k 1 : ℂ) ^ 2 * z t = 0 := by
      apply mul_left_cancel₀ hpi_ne
      rw [mul_zero]
      calc -4 * (Real.pi : ℂ) ^ 2 *
            (((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * deriv (deriv z) t + (k 1 : ℂ) ^ 2 * z t)
          = -4 * (Real.pi : ℂ) ^ 2 *
              (((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * deriv (deriv y) t + (k 1 : ℂ) ^ 2 * y t) -
            (-4 * (Real.pi : ℂ) ^ 2 *
              (((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * deriv (deriv (poincareIVPMode c lam k)) t +
                (k 1 : ℂ) ^ 2 * poincareIVPMode c lam k t)) := by
              rw [hddz]
              dsimp only [z]
              ring
        _ = 0 := hdiff_eq
    have hfreq : ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
        ((poincareFreq (k 0) (k 1) : ℝ) : ℂ) ^ 2 = (k 1 : ℂ) ^ 2 := by
      exact_mod_cast poincareFreq_sq_mul (k 0) (k 1)
    apply mul_left_cancel₀ hksqC_ne
    rw [mul_zero, mul_add, ← mul_assoc, hfreq]
    exact hcomb
  have hre : ∀ t : ℝ, (z t).re = 0 :=
    eq_zero_of_clm_homog_harmonic_ivp Complex.reCLM hz1 hz2 hz0 hz'0 hz_ode
  have him : ∀ t : ℝ, (z t).im = 0 :=
    eq_zero_of_clm_homog_harmonic_ivp Complex.imCLM hz1 hz2 hz0 hz'0 hz_ode
  intro t
  exact sub_eq_zero.1 (Complex.ext (hre t) (him t))

/-- Whenever `0 < lam < 1` and `squareRotNumber lam` is irrational, `poincareSymbol lam (k 0) (k 1)`
is nonzero for every nonzero mode `k ≠ 0`. -/
theorem poincareSymbol_ne_zero_of_irrational {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hirr : Irrational (squareRotNumber lam)) {k : Fin 2 → ℤ} (hk : k ≠ 0) :
    poincareSymbol lam (k 0) (k 1) ≠ 0 := by
  by_cases hk0 : k 0 = 0
  · have hk1 : k 1 ≠ 0 := fun h ↦ hk (funext fun i ↦ by fin_cases i <;> [exact hk0; exact h])
    rw [hk0, poincareSymbol_zero_left]
    have h1lam : 0 < 1 - lam ^ 2 := by nlinarith
    have hk1_sq : (k 1 : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Int.cast_ne_zero.2 hk1)
    exact neg_ne_zero.2 (mul_ne_zero h1lam.ne' hk1_sq)
  · by_cases hk1 : k 1 = 0
    · rw [hk1, poincareSymbol_zero_right]
      exact mul_ne_zero (pow_ne_zero 2 h0.ne') (pow_ne_zero 2 (Int.cast_ne_zero.2 hk0))
    · rw [poincareSymbol_factor h0.le h1.le]
      have hS_pos : 0 < Real.sqrt (1 - lam ^ 2) := Real.sqrt_pos.2 (by nlinarith)
      have ha_pos : (0 : ℝ) < |(k 0 : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk0)
      have hb_pos : (0 : ℝ) < |(k 1 : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hk1)
      have hplus_ne : |(k 0 : ℝ)| * lam + |(k 1 : ℝ)| * Real.sqrt (1 - lam ^ 2) ≠ 0 := by
        positivity
      refine mul_ne_zero ?_ hplus_ne
      intro hzero
      have heq : |(k 0 : ℝ)| * lam = |(k 1 : ℝ)| * Real.sqrt (1 - lam ^ 2) := sub_eq_zero.1 hzero
      have hn0 : ((k 0).natAbs : ℝ) = |(k 0 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hn1 : ((k 1).natAbs : ℝ) = |(k 1 : ℝ)| := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      have hden : Real.sqrt (1 - lam ^ 2) + lam ≠ 0 := by positivity
      have hsum_ne : (((k 0).natAbs + (k 1).natAbs : ℕ) : ℝ) ≠ 0 := by
        push_cast; rw [hn0, hn1]; linarith
      let q₀ : ℚ := ((k 1).natAbs : ℚ) / (((k 0).natAbs + (k 1).natAbs : ℕ) : ℚ)
      have hrat : squareRotNumber lam = (q₀ : ℝ) := by
        have hq₀ : (q₀ : ℝ) = ((k 1).natAbs : ℝ) / (((k 0).natAbs + (k 1).natAbs : ℕ) : ℝ) := by
          dsimp only [q₀]
          push_cast
          rfl
        rw [hq₀, squareRotNumber_def]
        have hn0' : ((k 0).natAbs : ℝ) * lam = ((k 1).natAbs : ℝ) * Real.sqrt (1 - lam ^ 2) := by
          simpa [hn0, hn1] using heq
        rw [div_eq_iff hden]
        apply mul_right_cancel₀ hsum_ne
        calc lam * (((k 0).natAbs + (k 1).natAbs : ℕ) : ℝ)
            = ((k 0).natAbs : ℝ) * lam + ((k 1).natAbs : ℝ) * lam := by push_cast; ring
          _ = ((k 1).natAbs : ℝ) * (Real.sqrt (1 - lam ^ 2) + lam) := by rw [hn0']; ring
          _ = ((k 1).natAbs : ℝ) / (((k 0).natAbs + (k 1).natAbs : ℕ) : ℝ) *
                (Real.sqrt (1 - lam ^ 2) + lam) * (((k 0).natAbs + (k 1).natAbs : ℕ) : ℝ) := by
              field_simp [hsum_ne]
      exact hirr.ne_rat q₀ hrat

/-- Every solution of `IsModewisePoincareIVP` with irrational square rotation number has Fourier
modes equal to `poincareIVPMode` for all nonzero wavevectors `k ≠ 0`. -/
theorem eq_poincareIVPMode_of_isModewisePoincareIVP {f : UnitAddTorus (Fin 2) → ℂ} {lam : ℝ}
    {u : ℝ → UnitAddTorus (Fin 2) → ℂ} (h0 : 0 < lam) (h1 : lam < 1)
    (hirr : Irrational (squareRotNumber lam)) (hu : IsModewisePoincareIVP f lam u)
    {k : Fin 2 → ℤ} (hk : k ≠ 0) (t : ℝ) :
    mFourierCoeff (u t) k = poincareIVPMode (mFourierCoeff f k) lam k t :=
  eq_poincareIVPMode_of_ode hk (poincareSymbol_ne_zero_of_irrational h0 h1 hirr hk)
    (hu.toODE.differentiable k) (hu.toODE.differentiable_deriv k) (hu.init_val k)
    (hu.init_deriv k) (hu.toODE.ode k) t

/-- Counterexample showing that the particular mode in Eq. `\ref{eq:fourierexplicit}` solves the
inhomogeneous ODE `\ref{eq:3}` yet fails the zero initial condition `u|_{t=0} = 0` when
`\hat{f}(k) ≠ 0`. -/
theorem counterexample_eq_fourierexplicit_initial :
    let c : ℂ := 1
    let lam : ℝ := 1 / Real.sqrt 3
    let k : Fin 2 → ℤ := ![1, 1]
    Differentiable ℝ (poincareParticularMode c lam k) ∧
      Differentiable ℝ (deriv (poincareParticularMode c lam k)) ∧
      (∀ t : ℝ,
        -4 * (Real.pi : ℂ) ^ 2 *
            ((((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
                deriv (deriv (poincareParticularMode c lam k)) t) +
              (k 1 : ℂ) ^ 2 * poincareParticularMode c lam k t) =
          c * (Real.cos (lam * t) : ℂ)) ∧
      poincareParticularMode c lam k 0 = -(3 / (4 * (Real.pi : ℂ) ^ 2)) ∧
      poincareParticularMode c lam k 0 ≠ 0 := by
  intro c lam k
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlam_sq : lam ^ 2 = 1 / 3 := by
    dsimp only [lam]; rw [one_div, inv_pow, hs3_sq, one_div]
  have hsym_val : poincareSymbol lam (k 0) (k 1) = -(1 / 3 : ℝ) := by
    rw [poincareSymbol_def]
    simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_pow, one_mul]
    rw [hlam_sq]; norm_num
  set D : ℝ := 4 * Real.pi ^ 2 * poincareSymbol lam (k 0) (k 1)
  have hD_val : D = -(4 * Real.pi ^ 2 / 3) := by dsimp only [D]; rw [hsym_val]; ring
  have hD_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 <| by
    rw [hD_val]; have : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos; linarith
  have hd1 : ∀ t : ℝ,
      HasDerivAt (poincareParticularMode c lam k)
        (c / (D : ℂ) * ((-lam * Real.sin (lam * t) : ℝ) : ℂ)) t := fun t ↦ by
    refine (((hasDerivAt_cos_mul lam t).ofReal_comp).const_mul (c / (D : ℂ))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    rw [poincareParticularMode_def]; dsimp only [D]; ring
  have hd1_eq : deriv (poincareParticularMode c lam k) =
      fun t : ℝ ↦ c / (D : ℂ) * ((-lam * Real.sin (lam * t) : ℝ) : ℂ) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ,
      HasDerivAt (deriv (poincareParticularMode c lam k))
        (c / (D : ℂ) * ((-lam ^ 2 * Real.cos (lam * t) : ℝ) : ℂ)) t := fun t ↦ by
    rw [hd1_eq]
    have hsub : HasDerivAt (fun s : ℝ ↦ -lam * Real.sin (lam * s))
        (-lam * (lam * Real.cos (lam * t))) t :=
      (hasDerivAt_sin_mul lam t).const_mul (-lam)
    exact ((hsub.congr_deriv (by ring)).ofReal_comp).const_mul (c / (D : ℂ))
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have h0_val : poincareParticularMode c lam k 0 = -(3 / (4 * (Real.pi : ℂ) ^ 2)) := by
    rw [poincareParticularMode_def]
    change c * (Real.cos (lam * 0) : ℂ) / (D : ℂ) = _
    rw [mul_zero, Real.cos_zero, Complex.ofReal_one, hD_val]
    dsimp only [c]; push_cast; field_simp [hpiC]
  refine ⟨fun t ↦ (hd1 t).differentiableAt, fun t ↦ (hd2 t).differentiableAt, fun t ↦ ?_,
    h0_val, ?_⟩
  · rw [(hd2 t).deriv, poincareParticularMode_def]
    have hD_eq : -4 * (Real.pi : ℂ) ^ 2 * ((k 1 : ℂ) ^ 2 -
        ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * (lam : ℂ) ^ 2) = (D : ℂ) := by
      dsimp only [D]; rw [poincareSymbol_def]; push_cast; ring
    calc -4 * (Real.pi : ℂ) ^ 2 *
          ((((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) *
              (c / (D : ℂ) * ((-lam ^ 2 * Real.cos (lam * t) : ℝ) : ℂ))) +
            (k 1 : ℂ) ^ 2 * (c * (Real.cos (lam * t) : ℂ) / (D : ℂ)))
        = (c / (D : ℂ)) * (-4 * (Real.pi : ℂ) ^ 2 *
            ((k 1 : ℂ) ^ 2 - ((k 0 : ℂ) ^ 2 + (k 1 : ℂ) ^ 2) * (lam : ℂ) ^ 2) *
              (Real.cos (lam * t) : ℂ)) := by push_cast; ring
      _ = (c / (D : ℂ)) * ((D : ℂ) * (Real.cos (lam * t) : ℂ)) := by rw [hD_eq]
      _ = c * (Real.cos (lam * t) : ℂ) := by field_simp [hD_ne]
  · rw [h0_val]; simp [hpiC]

/-- Norm identity for `poincareIVPMode c lam k t`. -/
lemma norm_poincareIVPMode_eq (c : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) :
    ‖poincareIVPMode c lam k t‖ =
      ‖c‖ * |Real.cos (lam * t) - Real.cos (poincareFreq (k 0) (k 1) * t)| /
        (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹| := by
  rw [poincareIVPMode_def, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
  rw [abs_mul, abs_of_pos hpi, div_eq_mul_inv, mul_inv, ← abs_inv, div_eq_mul_inv]
  ring

/-- Universal modewise upper bound `‖poincareIVPMode c lam k t‖ ≤ ‖c‖ / (2π²) * |P(λ; k)⁻¹|`. -/
lemma norm_poincareIVPMode_le_inv_symbol (c : ℂ) (lam : ℝ) (k : Fin 2 → ℤ) (t : ℝ) :
    ‖poincareIVPMode c lam k t‖ ≤
      ‖c‖ * (1 / (2 * Real.pi ^ 2)) * |(poincareSymbol lam (k 0) (k 1))⁻¹| := by
  rw [norm_poincareIVPMode_eq]
  have h1 : |Real.cos (lam * t)| ≤ 1 := Real.abs_cos_le_one (lam * t)
  have h2 : |Real.cos (poincareFreq (k 0) (k 1) * t)| ≤ 1 :=
    Real.abs_cos_le_one (poincareFreq (k 0) (k 1) * t)
  have hcos : |Real.cos (lam * t) - Real.cos (poincareFreq (k 0) (k 1) * t)| ≤ 2 :=
    (abs_sub _ _).trans (by linarith)
  calc ‖c‖ * |Real.cos (lam * t) - Real.cos (poincareFreq (k 0) (k 1) * t)| /
        (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹|
      ≤ ‖c‖ * 2 / (4 * Real.pi ^ 2) * |(poincareSymbol lam (k 0) (k 1))⁻¹| := by gcongr
    _ = ‖c‖ * (1 / (2 * Real.pi ^ 2)) * |(poincareSymbol lam (k 0) (k 1))⁻¹| := by ring

private lemma abs_inv_poincareSymbol_le_of_axis_or_bound {lam p K₀ : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) (hp : 0 ≤ p)
    (hK₀_axis : max (lam ^ 2)⁻¹ (1 - lam ^ 2)⁻¹ ≤ K₀) {k : Fin 2 → ℤ}
    (hinterior : k 0 ≠ 0 → k 1 ≠ 0 →
      |(poincareSymbol lam (k 0) (k 1))⁻¹| ≤
        K₀ * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p) :
    |(poincareSymbol lam (k 0) (k 1))⁻¹| ≤
      K₀ * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p := by
  have hK₀_nonneg : 0 ≤ K₀ := (le_trans (by positivity) (le_max_left _ _)).trans hK₀_axis
  have hweight : (1 : ℝ) ≤ (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p := by
    have hsum : (1 : ℝ) ≤ 1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
      linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)]
    exact Real.one_le_rpow (Real.one_le_sqrt.2 hsum) hp
  by_cases hk0 : k 0 = 0
  · by_cases hk1 : k 1 = 0
    · rw [hk0, hk1, poincareSymbol_zero_right]
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, inv_zero, abs_zero]
      exact mul_nonneg hK₀_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    · have h1lam : 0 < 1 - lam ^ 2 := by nlinarith
      have hax := (poincareSymbol_axis_snd h0.le h1 hp hk1).1
      have hk1_sq : (1 : ℝ) ≤ (k 1 : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(k 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hk1
        nlinarith [sq_abs (k 1 : ℝ)]
      have hle1 : |(poincareSymbol lam (k 0) (k 1))⁻¹| ≤ (1 - lam ^ 2)⁻¹ := by
        rw [hk0, hax, inv_le_inv₀ (mul_pos h1lam (by linarith)) h1lam]
        exact le_mul_of_one_le_right h1lam.le hk1_sq
      calc |(poincareSymbol lam (k 0) (k 1))⁻¹|
          ≤ (1 - lam ^ 2)⁻¹ * 1 := by simpa using hle1
        _ ≤ K₀ * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p :=
            mul_le_mul ((le_max_right _ _).trans hK₀_axis) hweight zero_le_one hK₀_nonneg
  · by_cases hk1 : k 1 = 0
    · have hax := (poincareSymbol_axis_fst h0 hp hk0).1
      have hk0_sq : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
        nlinarith [sq_abs (k 0 : ℝ)]
      have hle1 : |(poincareSymbol lam (k 0) (k 1))⁻¹| ≤ (lam ^ 2)⁻¹ := by
        rw [hk1, hax, inv_le_inv₀ (mul_pos (sq_pos_of_pos h0) (by linarith)) (sq_pos_of_pos h0)]
        exact le_mul_of_one_le_right (sq_nonneg _) hk0_sq
      calc |(poincareSymbol lam (k 0) (k 1))⁻¹|
          ≤ (lam ^ 2)⁻¹ * 1 := by simpa using hle1
        _ ≤ K₀ * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p :=
            mul_le_mul ((le_max_left _ _).trans hK₀_axis) hweight zero_le_one hK₀_nonneg
    · exact hinterior hk0 hk1

private lemma norm_poincareIVPMode_le_of_inv_bound {lam p K₀ : ℝ} {c : ℂ} {k : Fin 2 → ℤ} {t : ℝ}
    (hinv : |(poincareSymbol lam (k 0) (k 1))⁻¹| ≤
      K₀ * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p) :
    ‖poincareIVPMode c lam k t‖ ≤
      ‖c‖ * (K₀ / (2 * Real.pi ^ 2)) *
        (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p := by
  calc ‖poincareIVPMode c lam k t‖
      ≤ ‖c‖ * (1 / (2 * Real.pi ^ 2)) * |(poincareSymbol lam (k 0) (k 1))⁻¹| :=
        norm_poincareIVPMode_le_inv_symbol c lam k t
    _ ≤ ‖c‖ * (1 / (2 * Real.pi ^ 2)) *
          (K₀ * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p) := by gcongr
    _ = ‖c‖ * (K₀ / (2 * Real.pi ^ 2)) *
          (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p := by ring

private lemma norm_poincareIVPMode_lt_of_le {lam p : ℝ}
    (hex : ∃ C₀ > 0, ∀ (c : ℂ) (k : Fin 2 → ℤ) (t : ℝ),
      ‖poincareIVPMode c lam k t‖ ≤
        ‖c‖ * C₀ * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p) :
    ∃ C' > 0, ∀ (c : ℂ) (k : Fin 2 → ℤ) (t : ℝ), c ≠ 0 →
      ‖poincareIVPMode c lam k t‖ <
        ‖c‖ * C' * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p := by
  obtain ⟨C₀, hC₀_pos, hle⟩ := hex
  refine ⟨2 * C₀, by positivity, fun c k t hc ↦ ?_⟩
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hpow_pos : 0 < (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p :=
    Real.rpow_pos_of_pos
      (Real.sqrt_pos.2 (by linarith [sq_nonneg (k 0 : ℝ), sq_nonneg (k 1 : ℝ)])) _
  calc ‖poincareIVPMode c lam k t‖
      ≤ ‖c‖ * C₀ * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p := hle c k t
    _ < ‖c‖ * (2 * C₀) * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ p := by
        nlinarith [mul_pos hc_pos hC₀_pos]

/-- Explicit-constant upper bound for `poincareIVPMode` with exponent `1 + β` valid for all
wavevectors `k : Fin 2 → ℤ` (both off-axis and axis modes) and all times `t`. -/
theorem norm_poincareIVPMode_le_of_isBetaDiophantineWith {lam C β : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) (hD : IsBetaDiophantineWith C β (squareRotNumber lam))
    (c : ℂ) (k : Fin 2 → ℤ) (t : ℝ) :
    let K : ℝ := max (2 ^ ((1 + β) / 2) / C) (max (lam ^ 2)⁻¹ (1 - lam ^ 2)⁻¹) / (2 * Real.pi ^ 2)
    ‖poincareIVPMode c lam k t‖ ≤
      ‖c‖ * K * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ (1 + β) := by
  dsimp only
  have hβ : 0 ≤ β := hD.nonneg_beta
  refine norm_poincareIVPMode_le_of_inv_bound
    (abs_inv_poincareSymbol_le_of_axis_or_bound h0 h1 (by linarith) (le_max_right _ _)
      fun hk0 hk1 ↦ (inv_poincareSymbol_lt_of_isBetaDiophantineWith h0 h1 hD hk0 hk1).2.le.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)))

/-- Existential-constant form of Proposition 3.3 with exponent
`1 + β`, valid for all wavevectors `k : Fin 2 → ℤ` and times `t`. -/
theorem norm_poincareIVPMode_le {lam β : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    ∃ C' > 0, ∀ (c : ℂ) (k : Fin 2 → ℤ) (t : ℝ),
      ‖poincareIVPMode c lam k t‖ ≤
        ‖c‖ * C' * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ (1 + β) := by
  obtain ⟨C, hDC⟩ := hD
  have h1' : 0 < 2 ^ ((1 + β) / 2) / C := div_pos (Real.rpow_pos_of_pos zero_lt_two _) hDC.pos
  exact ⟨max (2 ^ ((1 + β) / 2) / C) (max (lam ^ 2)⁻¹ (1 - lam ^ 2)⁻¹) / (2 * Real.pi ^ 2),
    by positivity, fun c k t ↦ norm_poincareIVPMode_le_of_isBetaDiophantineWith h0 h1 hDC c k t⟩

/-- Existential-constant strict form of Proposition 3.3 with
exponent `1 + β` for any nonzero Fourier coefficient `c ≠ 0` (such as `c = mFourierCoeff f k ≠ 0`),
valid for all wavevectors `k : Fin 2 → ℤ` and times `t`. -/
theorem norm_poincareIVPMode_lt_of_ne_zero {lam β : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    ∃ C' > 0, ∀ (c : ℂ) (k : Fin 2 → ℤ) (t : ℝ), c ≠ 0 →
      ‖poincareIVPMode c lam k t‖ <
        ‖c‖ * C' * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ (1 + β) :=
  norm_poincareIVPMode_lt_of_le (norm_poincareIVPMode_le h0 h1 hD)

/-- Sharper existential-constant bound for `poincareIVPMode` with exponent `β` rather than `1 + β`,
valid for all wavevectors `k : Fin 2 → ℤ` and times `t`. -/
theorem norm_poincareIVPMode_sharp_le {lam β : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    ∃ C'' > 0, ∀ (c : ℂ) (k : Fin 2 → ℤ) (t : ℝ),
      ‖poincareIVPMode c lam k t‖ ≤
        ‖c‖ * C'' * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ β := by
  obtain ⟨C₀, hC₀_pos, hsharp⟩ := exists_const_inv_poincareSymbol_sharp_lt h0 h1 hD
  have hβ : 0 ≤ β := hD.nonneg_beta
  have hK₀_pos : 0 < max C₀ (max (lam ^ 2)⁻¹ (1 - lam ^ 2)⁻¹) :=
    lt_of_lt_of_le hC₀_pos (le_max_left _ _)
  exact ⟨max C₀ (max (lam ^ 2)⁻¹ (1 - lam ^ 2)⁻¹) / (2 * Real.pi ^ 2), by positivity,
    fun c k t ↦ norm_poincareIVPMode_le_of_inv_bound
      (abs_inv_poincareSymbol_le_of_axis_or_bound h0 h1 hβ (le_max_right _ _)
        fun hk0 hk1 ↦ (hsharp (k 0) (k 1) hk0 hk1).le.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)))⟩

/-- Sharper existential-constant strict bound for `poincareIVPMode` with exponent `β` rather than
`1 + β` for any nonzero Fourier coefficient `c ≠ 0`, valid for all wavevectors `k : Fin 2 → ℤ`
and times `t`. -/
theorem norm_poincareIVPMode_sharp_lt_of_ne_zero {lam β : ℝ} (h0 : 0 < lam) (h1 : lam < 1)
    (hD : IsBetaDiophantine β (squareRotNumber lam)) :
    ∃ C'' > 0, ∀ (c : ℂ) (k : Fin 2 → ℤ) (t : ℝ), c ≠ 0 →
      ‖poincareIVPMode c lam k t‖ <
        ‖c‖ * C'' * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ β :=
  norm_poincareIVPMode_lt_of_le (norm_poincareIVPMode_sharp_le h0 h1 hD)

/-- Counterexample showing that Proposition 3.3's strict inequality fails whenever `\hat{f}(k) = 0`
(for any constant `C' > 0`, e.g. `f = 0`). -/
theorem counterexample_prop_bigboundingprop_zero_coeff (lam C' β : ℝ) (k : Fin 2 → ℤ) (t : ℝ) :
    ¬ (‖poincareIVPMode (mFourierCoeff (0 : UnitAddTorus (Fin 2) → ℂ) k) lam k t‖ <
        ‖mFourierCoeff (0 : UnitAddTorus (Fin 2) → ℂ) k‖ * C' *
          (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ (1 + β)) := by
  have h0 : mFourierCoeff (0 : UnitAddTorus (Fin 2) → ℂ) k = 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp
  rw [h0, poincareIVPMode_zero_coeff, norm_zero, zero_mul, zero_mul]
  exact lt_irrefl 0

/-- Counterexample showing that reusing the Diophantine constant `C` verbatim in Proposition 3.3
fails even for nonzero modes and nonzero forcing: for `lam = 1 / √3`, `β = 1`, `C = 1 / 1000`,
`k = ![1, 1]`, and `t = 2 * π * √3`, the mode norm exceeds `C * (√(1 + k₁² + k₂²))^(1 + β)`. -/
theorem counterexample_prop_bigboundingprop_same_constant :
    let lam : ℝ := 1 / Real.sqrt 3
    let β : ℝ := 1
    let C : ℝ := 1 / 1000
    let k : Fin 2 → ℤ := ![1, 1]
    let t : ℝ := 2 * Real.pi * Real.sqrt 3
    let f : UnitAddTorus (Fin 2) → ℂ := ⇑(mFourier k)
    0 < lam ∧ lam < 1 ∧ 0 < β ∧ 0 < C ∧
      IsBetaDiophantineWith C β (squareRotNumber lam) ∧
      mFourierCoeff f k = 1 ∧
      ‖mFourierCoeff f k‖ * C * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ (1 + β) <
        ‖poincareIVPMode (mFourierCoeff f k) lam k t‖ := by
  intro lam β C k t f
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have h0 : 0 < lam := by dsimp only [lam]; positivity
  have h1 : lam < 1 := by dsimp only [lam]; exact (div_lt_one hs3_pos).2 hs3_gt
  have hD : IsBetaDiophantineWith C β (squareRotNumber lam) := by
    dsimp only [lam, β, C]
    rw [squareRotNumber_one_div_sqrt_three]
    exact (isBetaDiophantineWith_sqrt_two_sub_one zero_le_one).mono_const (by norm_num)
      (by norm_num)
  have hf_coeff : mFourierCoeff f k = 1 := by
    dsimp only [f]
    rw [TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_eq_same]
  have hs3_sq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrhs_bound :
      ‖mFourierCoeff f k‖ * C * (Real.sqrt (1 + (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) ^ (1 + β) =
        3 / 1000 := by
    rw [hf_coeff, norm_one, one_mul]
    dsimp only [C, β, k]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_pow]
    rw [show (1 + 1 + 1 : ℝ) = 3 by norm_num,
      show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hs3_sq]
    norm_num
  have hlam_t : Real.cos (lam * t) = 1 := by
    have hmul : lam * t = 2 * Real.pi := by dsimp only [lam, t]; field_simp [hs3_pos.ne']
    rw [hmul, Real.cos_two_pi]
  have hcos_ω : Real.cos (poincareFreq (k 0) (k 1) * t) ≤ 1 / 2 := by
    set θ : ℝ := poincareFreq (k 0) (k 1) * t - 2 * Real.pi
    have hs3_lt : Real.sqrt (3 / 2 : ℝ) < 5 / 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    have hs3_gt' : (6 / 5 : ℝ) < Real.sqrt (3 / 2 : ℝ) :=
      (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    have hratio : poincareFreq (k 0) (k 1) * t = 2 * Real.pi * Real.sqrt (3 / 2 : ℝ) := by
      rw [poincareFreq_def]
      simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, abs_one, one_pow]
      dsimp only [t]
      rw [show (1 + 1 : ℝ) = 2 by norm_num, Real.sqrt_div (by norm_num)]
      ring
    have hθ_lo : Real.pi / 3 < θ := by dsimp only [θ]; rw [hratio]; nlinarith [Real.pi_pos]
    have hθ_hi : θ < Real.pi := by dsimp only [θ]; rw [hratio]; nlinarith [Real.pi_pos]
    rw [show poincareFreq (k 0) (k 1) * t = θ + 2 * Real.pi by dsimp only [θ]; ring,
      Real.cos_add_two_pi, ← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], hθ_hi.le⟩ hθ_lo.le
  have hcos_diff : 1 / 2 ≤ |Real.cos (lam * t) - Real.cos (poincareFreq (k 0) (k 1) * t)| := by
    rw [hlam_t]; exact le_trans (by linarith) (le_abs_self _)
  have hsym_inv : |(poincareSymbol lam (k 0) (k 1))⁻¹| = 3 := by
    have hlam_sq : lam ^ 2 = 1 / 3 := by
      dsimp only [lam]; rw [one_div, inv_pow, hs3_sq, one_div]
    rw [poincareSymbol_def]
    simp only [k, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, one_pow, one_mul]
    rw [hlam_sq]; norm_num
  have hmode_ge : 3 / (8 * Real.pi ^ 2) ≤ ‖poincareIVPMode (mFourierCoeff f k) lam k t‖ := by
    rw [norm_poincareIVPMode_eq, hf_coeff, norm_one, one_mul, hsym_inv]
    calc 3 / (8 * Real.pi ^ 2) = (1 / 2) / (4 * Real.pi ^ 2) * 3 := by ring
      _ ≤ |Real.cos (lam * t) - Real.cos (poincareFreq (k 0) (k 1) * t)| /
            (4 * Real.pi ^ 2) * 3 := by gcongr
  have hstrict : (3 / 1000 : ℝ) < 3 / (8 * Real.pi ^ 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hpi2 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    nlinarith
  refine ⟨h0, h1, by norm_num, by norm_num, hD, hf_coeff, ?_⟩
  rw [hrhs_bound]; exact hstrict.trans_le hmode_ge

end ExplicitModesAndBounds

end Papers.arxiv_2210_13384
