module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Formation of
  singularities for a family of 1D quasilinear wave equations", arXiv:2203.04807 (v1),
  https://arxiv.org/abs/2203.04807. Public domain dedication under CC0 1.0
  (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
  https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
  Lean 4; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Foundations for 1D Quasilinear Wave Equations and Characteristic Curves

This module develops the foundational analytic definitions and basic identities for the
one-parameter family of 1D quasilinear wave equations
$$u_{tt} = c(u)^2 u_{xx} + \lambda c(u) c'(u) (u_x)^2$$
studied by Yuusuke Sugiyama ("Formation of singularities for a family of 1D quasilinear wave
equations", `arXiv:2203.04807`).

## Main declarations

* `Papers.arxiv_2203_04807.dt`, `Papers.arxiv_2203_04807.dx`,
  `Papers.arxiv_2203_04807.dtt`, `Papers.arxiv_2203_04807.dxx`,
  `Papers.arxiv_2203_04807.dtx`, `Papers.arxiv_2203_04807.dxt`,
  `Papers.arxiv_2203_04807.dtx_eq_dxt`: first- and second-order partial derivatives on
  `ℝ → ℝ → ℝ`, `HasDerivAt` / joint continuity lemmas for `C^2` functions, and Schwarz
  symmetry of mixed partials.
* `Papers.arxiv_2203_04807.riemannR`, `Papers.arxiv_2203_04807.riemannS`,
  `Papers.arxiv_2203_04807.dt_eq_half_add_riemann`,
  `Papers.arxiv_2203_04807.dx_eq_sub_riemann_div`,
  `Papers.arxiv_2203_04807.abs_dt_le_riemann`, `Papers.arxiv_2203_04807.abs_dx_le_riemann`:
  Riemann-type variables `R = u_t + c(u) u_x` and `S = u_t - c(u) u_x` with algebraic
  inversion and magnitude bounds.
* `Papers.arxiv_2203_04807.IsClassicalWaveSol`,
  `Papers.arxiv_2203_04807.HasCompactSpatialSupportOn`,
  `Papers.arxiv_2203_04807.HasScaledInitData`, `Papers.arxiv_2203_04807.lifespan`:
  classical PDE solution predicate, compact spatial support on time intervals, scaled initial
  data, and classical lifespan with basic API lemmas.
* `Papers.arxiv_2203_04807.firstOrder_R`, `Papers.arxiv_2203_04807.firstOrder_S`,
  `Papers.arxiv_2203_04807.firstOrder_R_expanded`,
  `Papers.arxiv_2203_04807.firstOrder_S_expanded`:
  reduction of the quasilinear wave equation to the first-order Riemann system.
* `Papers.arxiv_2203_04807.IsPlusChar`, `Papers.arxiv_2203_04807.IsMinusChar`,
  `Papers.arxiv_2203_04807.IsPlusSpaceChar`, `Papers.arxiv_2203_04807.IsMinusSpaceChar`,
  `Papers.arxiv_2203_04807.exists_isPlusChar_through`,
  `Papers.arxiv_2203_04807.exists_isMinusChar_through`,
  `Papers.arxiv_2203_04807.exists_plusSpaceChar_and_minusSpaceChar`,
  `Papers.arxiv_2203_04807.hasDerivAt_comp_plusChar`,
  `Papers.arxiv_2203_04807.hasDerivAt_comp_minusChar`,
  `Papers.arxiv_2203_04807.hasDerivAt_weighted_riemannR_minusChar`,
  `Papers.arxiv_2203_04807.hasDerivAt_weighted_riemannS_plusChar`: forward/backward characteristic
  curves in time and space variables, existence via `ODE.nonautFlow`, and weighted Riccati-type
  differential identities along characteristics.
* `Papers.arxiv_2203_04807.riemannR_nonpos_along_minusChar`,
  `Papers.arxiv_2203_04807.riemannS_nonpos_along_plusChar`,
  `Papers.arxiv_2203_04807.riemannR_nonpos_of_init_nonpos`,
  `Papers.arxiv_2203_04807.riemannS_nonpos_of_init_nonpos`: sign preservation (non-positivity) of
  `R` and `S` for `0 ≤ λ ≤ 2`, `c(u) > 0`, `c'(u) ≥ 0`.
* `Papers.arxiv_2203_04807.isClassicalWaveSol_const_travelingWave`: non-vacuity traveling-wave
  witness for constant wave speed.

## Source correspondence

- Eq. (1.1): `Papers.arxiv_2203_04807.IsClassicalWaveSol`.
- Eq. (1.3): `Papers.arxiv_2203_04807.HasScaledInitData`,
  `Papers.arxiv_2203_04807.riemannR_zero_of_hasScaledInitData`,
  `Papers.arxiv_2203_04807.riemannS_zero_of_hasScaledInitData`.
- Eq. (1.4): `Papers.arxiv_2203_04807.lifespan`,
  `Papers.arxiv_2203_04807.ofReal_le_lifespan_of_bounds`,
  `Papers.arxiv_2203_04807.lifespan_lt_top_of_le`.
- Eq. (1.12): `Papers.arxiv_2203_04807.firstOrder_R_expanded`,
  `Papers.arxiv_2203_04807.firstOrder_S_expanded`.
- Eq. (2.1): `Papers.arxiv_2203_04807.riemannR`,
  `Papers.arxiv_2203_04807.riemannS`.
- Eq. (2.2): `Papers.arxiv_2203_04807.firstOrder_R`,
  `Papers.arxiv_2203_04807.dx_eq_sub_riemann_div`,
  `Papers.arxiv_2203_04807.firstOrder_S`.
- Eq. (2.3): `Papers.arxiv_2203_04807.IsPlusChar`,
  `Papers.arxiv_2203_04807.IsMinusChar`,
  `Papers.arxiv_2203_04807.exists_isPlusChar_through`,
  `Papers.arxiv_2203_04807.exists_isMinusChar_through`.
- Eq. (2.4): `Papers.arxiv_2203_04807.IsPlusSpaceChar`,
  `Papers.arxiv_2203_04807.IsMinusSpaceChar`,
  `Papers.arxiv_2203_04807.exists_plusSpaceChar_and_minusSpaceChar`.
- Eq. (2.5):
  `Papers.arxiv_2203_04807.hasDerivAt_weighted_riemannR_minusChar`.
- Eq. (2.6):
  `Papers.arxiv_2203_04807.hasDerivAt_weighted_riemannS_plusChar`.
- Lemma 2.1: `Papers.arxiv_2203_04807.riemannR_nonpos_of_init_nonpos`,
  `Papers.arxiv_2203_04807.riemannS_nonpos_of_init_nonpos`.

## Formalization Notes

- In Lemma 2.1, the source omits the explicit spatial Lipschitz / boundedness
  assumption needed to guarantee existence of backward characteristic curves from `(t, x)` to
  `s = 0` on `[0, t]`; `riemannR_nonpos_of_init_nonpos` and `riemannS_nonpos_of_init_nonpos`
  state this Lipschitz condition explicitly (and it holds automatically when `u` has compact
  spatial support or bounded `|c'(u) u_x|`).
- In the proof of Lemma 2.1, the right-hand side of the differential inequality for
  `R̃ = c^{(λ - 1)/2} R` is written `c' c^{-(λ + 1)/2} R̃^2 / 4`, omitting the factor `λ`
  (since `0 ≤ λ ≤ 2`, `λ c' c^{-(λ + 1)/2} R̃^2 / 4` holds directly from eq. (2.5)).
-/

public section

noncomputable section

open Filter Function Set Topology
open scoped ENNReal

namespace Papers.arxiv_2203_04807

/-! ### 1. Partial derivatives on `ℝ → ℝ → ℝ` and `C^2` calculus helpers -/

section PartialDerivatives

/-- Time partial derivative `∂_t f(t, x)` of `f : ℝ → ℝ → ℝ`. -/
def dt (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s ↦ f s x) t

/-- Spatial partial derivative `∂_x f(t, x)` of `f : ℝ → ℝ → ℝ`. -/
def dx (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun y ↦ f t y) x

/-- Second time partial derivative `∂_t^2 f(t, x)`. -/
def dtt (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := dt (dt f) t x

/-- Second spatial partial derivative `∂_x^2 f(t, x)`. -/
def dxx (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := dx (dx f) t x

/-- Mixed partial derivative `∂_t ∂_x f(t, x)`. -/
def dtx (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := dt (dx f) t x

/-- Mixed partial derivative `∂_x ∂_t f(t, x)`. -/
def dxt (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := dx (dt f) t x

theorem dt_def (f : ℝ → ℝ → ℝ) : dt f = fun t x ↦ deriv (fun s ↦ f s x) t := by rfl

theorem dt_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) : dt f t x = deriv (fun s ↦ f s x) t := by rfl

theorem dx_def (f : ℝ → ℝ → ℝ) : dx f = fun t x ↦ deriv (fun y ↦ f t y) x := by rfl

theorem dx_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) : dx f t x = deriv (fun y ↦ f t y) x := by rfl

theorem dtt_def (f : ℝ → ℝ → ℝ) : dtt f = fun t x ↦ dt (dt f) t x := by rfl

theorem dtt_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) : dtt f t x = dt (dt f) t x := by rfl

theorem dxx_def (f : ℝ → ℝ → ℝ) : dxx f = fun t x ↦ dx (dx f) t x := by rfl

theorem dxx_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) : dxx f t x = dx (dx f) t x := by rfl

theorem dtx_def (f : ℝ → ℝ → ℝ) : dtx f = fun t x ↦ dt (dx f) t x := by rfl

theorem dtx_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) : dtx f t x = dt (dx f) t x := by rfl

theorem dxt_def (f : ℝ → ℝ → ℝ) : dxt f = fun t x ↦ dx (dt f) t x := by rfl

theorem dxt_apply (f : ℝ → ℝ → ℝ) (t x : ℝ) : dxt f t x = dx (dt f) t x := by rfl

private lemma hasDerivAt_time_of_differentiableAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ f s x) (fderiv ℝ (uncurry f) (t, x) (1, 0)) t :=
  hf.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, x)) t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

private lemma hasDerivAt_space_of_differentiableAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (t, x)) :
    HasDerivAt (fun y ↦ f t y) (fderiv ℝ (uncurry f) (t, x) (0, 1)) x :=
  hf.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ ↦ (t, y)) x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

private lemma dt_eq_fderiv_e1 {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (t, x)) :
    dt f t x = fderiv ℝ (uncurry f) (t, x) (1, 0) :=
  (hasDerivAt_time_of_differentiableAt hf).deriv

private lemma dx_eq_fderiv_e2 {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : DifferentiableAt ℝ (uncurry f) (t, x)) :
    dx f t x = fderiv ℝ (uncurry f) (t, x) (0, 1) :=
  (hasDerivAt_space_of_differentiableAt hf).deriv

/-- If `uncurry f` is `C^1` at `(t, x)`, then `s ↦ f s x` has derivative `dt f t x` at `t`. -/
theorem hasDerivAt_dt_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ f s x) (dt f t x) t := by
  have hd := hf.differentiableAt (by norm_num)
  rw [dt_eq_fderiv_e1 hd]
  exact hasDerivAt_time_of_differentiableAt hd

/-- If `uncurry f` is `C^1` at `(t, x)`, then `y ↦ f t y` has derivative `dx f t x` at `x`. -/
theorem hasDerivAt_dx_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t, x)) :
    HasDerivAt (fun y ↦ f t y) (dx f t x) x := by
  have hd := hf.differentiableAt (by norm_num)
  rw [dx_eq_fderiv_e2 hd]
  exact hasDerivAt_space_of_differentiableAt hd

/-- If `uncurry f` is `C^2` at `(t, x)`, then `uncurry (dt f)` is `C^1` at `(t, x)`. -/
theorem contDiffAt_dt_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContDiffAt ℝ 1 (uncurry (dt f)) (t, x) := by
  have hfd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p ((1 : ℝ), (0 : ℝ))) (t, x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (t, x)
      (hf.fderiv_right (m := 1) (by norm_num))
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (by norm_num)] with p hp
  exact dt_eq_fderiv_e1 (hp.differentiableAt (by norm_num))

/-- If `uncurry f` is `C^2` at `(t, x)`, then `uncurry (dx f)` is `C^1` at `(t, x)`. -/
theorem contDiffAt_dx_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContDiffAt ℝ 1 (uncurry (dx f)) (t, x) := by
  have hfd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p ((0 : ℝ), (1 : ℝ))) (t, x) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (t, x)
      (hf.fderiv_right (m := 1) (by norm_num))
  refine hfd.congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (by norm_num)] with p hp
  exact dx_eq_fderiv_e2 (hp.differentiableAt (by norm_num))

/-- If `uncurry f` is `C^2` at `(t, x)`, then `s ↦ dt f s x` has derivative `dtt f t x` at `t`. -/
theorem hasDerivAt_dtt_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ dt f s x) (dtt f t x) t :=
  hasDerivAt_dt_of_contDiffAt (contDiffAt_dt_of_contDiffAt hf)

/-- If `uncurry f` is `C^2` at `(t, x)`, then `y ↦ dx f t y` has derivative `dxx f t x` at `x`. -/
theorem hasDerivAt_dxx_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    HasDerivAt (fun y ↦ dx f t y) (dxx f t x) x :=
  hasDerivAt_dx_of_contDiffAt (contDiffAt_dx_of_contDiffAt hf)

/-- If `uncurry f` is `C^2` at `(t, x)`, then `s ↦ dx f s x` has derivative `dtx f t x` at `t`. -/
theorem hasDerivAt_dtx_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    HasDerivAt (fun s ↦ dx f s x) (dtx f t x) t :=
  hasDerivAt_dt_of_contDiffAt (contDiffAt_dx_of_contDiffAt hf)

/-- If `uncurry f` is `C^2` at `(t, x)`, then `y ↦ dt f t y` has derivative `dxt f t x` at `x`. -/
theorem hasDerivAt_dxt_of_contDiffAt {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    HasDerivAt (fun y ↦ dt f t y) (dxt f t x) x :=
  hasDerivAt_dx_of_contDiffAt (contDiffAt_dt_of_contDiffAt hf)

/-- **Schwarz symmetry of mixed partial derivatives**: if `uncurry f` is `C^2` at `(t, x)`, then
`dtx f t x = dxt f t x`. -/
theorem dtx_eq_dxt {f : ℝ → ℝ → ℝ} {t x : ℝ} (hf : ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    dtx f t x = dxt f t x := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) (t, x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ p in 𝓝 (t, x), ContDiffAt ℝ 2 (uncurry f) p := hf.eventually (by norm_num)
  have hsymm : fderiv ℝ (fderiv ℝ (uncurry f)) (t, x) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ (uncurry f)) (t, x) (0, 1) (1, 0) :=
    (hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])).eq (1, 0) (0, 1)
  have h1 : HasDerivAt (fun s ↦ dx f s x)
      (fderiv ℝ (fderiv ℝ (uncurry f)) (t, x) (1, 0) (0, 1)) t := by
    have hA : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (uncurry f)) (t, x))) (t, x) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp (t, x)
        hfd_diff.hasFDerivAt
    refine (hA.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, x)) t := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with s hs
    have hs' : ContDiffAt ℝ 2 (uncurry f) (s, x) := hs
    exact dx_eq_fderiv_e2 (hs'.differentiableAt (by norm_num))
  have h2 : HasDerivAt (fun y ↦ dt f t y)
      (fderiv ℝ (fderiv ℝ (uncurry f)) (t, x) (0, 1) (1, 0)) x := by
    have hA : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ (uncurry f) p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ (uncurry f)) (t, x))) (t, x) :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp (t, x)
        hfd_diff.hasFDerivAt
    refine (hA.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun y : ℝ ↦ (t, y)) x := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with y hy
    have hy' : ContDiffAt ℝ 2 (uncurry f) (t, y) := hy
    exact dt_eq_fderiv_e1 (hy'.differentiableAt (by norm_num))
  rw [dtx_apply, dt_apply, dxt_apply, dx_apply, h1.deriv, h2.deriv, hsymm]

/-- Total derivative of `t ↦ f t (γ t)` along a differentiable curve `γ` when `uncurry f` is
`C^1` at `(t, γ t)`. -/
theorem hasDerivAt_comp_curve {f : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t v : ℝ}
    (hf : ContDiffAt ℝ 1 (uncurry f) (t, γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s ↦ f s (γ s)) (dt f t (γ t) + v * dx f t (γ t)) t := by
  have hd := hf.differentiableAt (by norm_num)
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hγ)
  have hsplit : (1, v) = ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hval : fderiv ℝ (uncurry f) (t, γ t) (1, v) = dt f t (γ t) + v * dx f t (γ t) := by
    rw [hsplit, map_add, map_smul, smul_eq_mul, dt_eq_fderiv_e1 hd, dx_eq_fderiv_e2 hd]
  rwa [hval] at hcomp

/-- Joint continuity of `uncurry f` on `I ×ˢ univ` from `ContDiffAt ℝ 2`. -/
theorem continuousOn_uncurry_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry f) (I ×ˢ univ) :=
  fun p hp ↦ (hf p.1 hp.1 p.2).continuousAt.continuousWithinAt

/-- Joint continuity of `uncurry (dt f)` on `I ×ˢ univ` from `ContDiffAt ℝ 2`. -/
theorem continuousOn_uncurry_dt_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dt f)) (I ×ˢ univ) :=
  fun p hp ↦ (contDiffAt_dt_of_contDiffAt (hf p.1 hp.1 p.2)).continuousAt.continuousWithinAt

/-- Joint continuity of `uncurry (dx f)` on `I ×ˢ univ` from `ContDiffAt ℝ 2`. -/
theorem continuousOn_uncurry_dx_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dx f)) (I ×ˢ univ) :=
  fun p hp ↦ (contDiffAt_dx_of_contDiffAt (hf p.1 hp.1 p.2)).continuousAt.continuousWithinAt

end PartialDerivatives

/-! ### 2. Riemann-type variables `R` and `S` (eq. (2.1)) -/

section RiemannVariables

/-- First Riemann-type variable `R(t, x) = ∂_t u(t, x) + c(u(t, x)) ∂_x u(t, x)`. -/
def riemannR (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  dt u t x + c (u t x) * dx u t x

/-- Second Riemann-type variable `S(t, x) = ∂_t u(t, x) - c(u(t, x)) ∂_x u(t, x)`. -/
def riemannS (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  dt u t x - c (u t x) * dx u t x

theorem riemannR_def (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    riemannR c u = fun t x ↦ dt u t x + c (u t x) * dx u t x := by rfl

theorem riemannR_apply (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    riemannR c u t x = dt u t x + c (u t x) * dx u t x := by rfl

theorem riemannS_def (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    riemannS c u = fun t x ↦ dt u t x - c (u t x) * dx u t x := by rfl

theorem riemannS_apply (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    riemannS c u t x = dt u t x - c (u t x) * dx u t x := by rfl

/-- Recovery of `∂_t u` from the Riemann variables: `∂_t u = (R + S) / 2`. -/
theorem dt_eq_half_add_riemann (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    dt u t x = (riemannR c u t x + riemannS c u t x) / 2 := by
  simp only [riemannR_apply, riemannS_apply]; ring

/-- Recovery of `∂_x u` from the Riemann variables: `∂_x u = (R - S) / (2 c(u))` whenever
`c(u(t, x)) ≠ 0`. -/
theorem dx_eq_sub_riemann_div {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ} (hc : c (u t x) ≠ 0) :
    dx u t x = (riemannR c u t x - riemannS c u t x) / (2 * c (u t x)) := by
  simp only [riemannR_apply, riemannS_apply]; field_simp [hc]; ring

/-- Pointwise magnitude bound `|∂_t u| ≤ (|R| + |S|) / 2`. -/
theorem abs_dt_le_riemann (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    |dt u t x| ≤ (|riemannR c u t x| + |riemannS c u t x|) / 2 := by
  rw [dt_eq_half_add_riemann c u t x, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)

/-- Pointwise magnitude bound `|∂_x u| ≤ (|R| + |S|) / (2 c(u))` when `c(u(t, x)) > 0`. -/
theorem abs_dx_le_riemann {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ} (hc : 0 < c (u t x)) :
    |dx u t x| ≤ (|riemannR c u t x| + |riemannS c u t x|) / (2 * c (u t x)) := by
  rw [dx_eq_sub_riemann_div hc.ne', abs_div, abs_of_pos (by positivity : 0 < 2 * c (u t x))]
  exact div_le_div_of_nonneg_right (abs_sub _ _) (by positivity)

/-- Regularity `ContDiffAt ℝ 1` of `uncurry (riemannR c u)` when `uncurry u` is `C^2` and `c` is
`C^1` at `u t x`. -/
theorem contDiffAt_riemannR {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hc : ContDiffAt ℝ 1 c (u t x)) :
    ContDiffAt ℝ 1 (uncurry (riemannR c u)) (t, x) :=
  (contDiffAt_dt_of_contDiffAt hu).add
    ((hc.comp (t, x) (hu.of_le (by norm_num))).mul (contDiffAt_dx_of_contDiffAt hu))

/-- Regularity `ContDiffAt ℝ 1` of `uncurry (riemannS c u)` when `uncurry u` is `C^2` and `c` is
`C^1` at `u t x`. -/
theorem contDiffAt_riemannS {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hc : ContDiffAt ℝ 1 c (u t x)) :
    ContDiffAt ℝ 1 (uncurry (riemannS c u)) (t, x) :=
  (contDiffAt_dt_of_contDiffAt hu).sub
    ((hc.comp (t, x) (hu.of_le (by norm_num))).mul (contDiffAt_dx_of_contDiffAt hu))

end RiemannVariables

/-! ### 3. Classical wave solutions, compact spatial support, initial data, and lifespan -/

section ClassicalSolutions

/-- A classical `C^2` solution on `I × ℝ` to the 1D quasilinear wave equation
`u_{tt} = c(u)^2 u_{xx} + λ c(u) c'(u) (u_x)^2`. -/
structure IsClassicalWaveSol (c : ℝ → ℝ) (lam : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- `u` is jointly `C^2` at every `(t, x) ∈ I × ℝ`. -/
  contDiffAt_u : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry u) (t, x)
  /-- The wave speed `c` is `C^1` at `u(t, x)` for every `(t, x) ∈ I × ℝ`. -/
  contDiffAt_c : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 1 c (u t x)
  /-- The quasilinear wave equation holds pointwise on `I × ℝ`. -/
  pde : ∀ t ∈ I, ∀ x : ℝ,
    dtt u t x = (c (u t x)) ^ 2 * dxx u t x +
      lam * c (u t x) * deriv c (u t x) * (dx u t x) ^ 2

theorem isClassicalWaveSol_iff (c : ℝ → ℝ) (lam : ℝ) (I : Set ℝ) (u : ℝ → ℝ → ℝ) :
    IsClassicalWaveSol c lam I u ↔
      (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry u) (t, x)) ∧
      (∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 1 c (u t x)) ∧
      (∀ t ∈ I, ∀ x : ℝ,
        dtt u t x = (c (u t x)) ^ 2 * dxx u t x +
          lam * c (u t x) * deriv c (u t x) * (dx u t x) ^ 2) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Restriction of a classical wave solution to a smaller time set `J ⊆ I`. -/
theorem IsClassicalWaveSol.mono {c : ℝ → ℝ} {lam : ℝ} {I J : Set ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalWaveSol c lam I u) (hJI : J ⊆ I) :
    IsClassicalWaveSol c lam J u :=
  ⟨fun t ht ↦ h.contDiffAt_u t (hJI ht),
   fun t ht ↦ h.contDiffAt_c t (hJI ht),
   fun t ht ↦ h.pde t (hJI ht)⟩

/-- Joint continuity of `(t, x) ↦ c(u(t, x))` on `I ×ˢ univ` for a classical wave solution. -/
theorem IsClassicalWaveSol.continuousOn_c_comp {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (h : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry fun t x ↦ c (u t x)) (I ×ˢ univ) := fun p hp ↦
  ContinuousAt.continuousWithinAt <|
    (h.contDiffAt_c p.1 hp.1 p.2).continuousAt.comp (x := (p.1, p.2))
      (h.contDiffAt_u p.1 hp.1 p.2).continuousAt

/-- Compact spatial support on every compact prefix `[0, T']` (`T' ∈ I`): for each `T' ∈ I` there
exists `M > 0` such that `u(t, x) = 0` for all `t ∈ [0, T']` and `|x| ≥ M`. -/
def HasCompactSpatialSupportOn (u : ℝ → ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ T' ∈ I, ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0

theorem hasCompactSpatialSupportOn_def (u : ℝ → ℝ → ℝ) (I : Set ℝ) :
    HasCompactSpatialSupportOn u I =
      (∀ T' ∈ I, ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0) := by rfl

theorem hasCompactSpatialSupportOn_iff (u : ℝ → ℝ → ℝ) (I : Set ℝ) :
    HasCompactSpatialSupportOn u I ↔
      ∀ T' ∈ I, ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u t x = 0 := Iff.rfl

/-- If `u(t, x) = 0` for all `|x| ≥ M` and `t ∈ [0, T']`, then `dx u t x = 0` for `|x| > M`. -/
theorem dx_eq_zero_of_abs_gt {u : ℝ → ℝ → ℝ} {T' M t x : ℝ}
    (hsupp : ∀ s ∈ Icc 0 T', ∀ y : ℝ, M ≤ |y| → u s y = 0)
    (ht : t ∈ Icc 0 T') (hx : M < |x|) :
    dx u t x = 0 := by
  have hev : (fun y ↦ u t y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    have hopen : IsOpen {y : ℝ | M < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hsupp t ht y hy.le
  rw [dx_apply, hev.deriv_eq, deriv_const]

/-- If `u(s, x) = 0` for `s ∈ [0, T']` (`T' > 0`) and `|x| ≥ M`, and `s ↦ u s x` is differentiable
at `t ∈ [0, T']`, then `dt u t x = 0`. -/
theorem dt_eq_zero_of_abs_ge {u : ℝ → ℝ → ℝ} {T' M t x : ℝ}
    (hsupp : ∀ s ∈ Icc 0 T', ∀ y : ℝ, M ≤ |y| → u s y = 0)
    (hT' : 0 < T') (ht : t ∈ Icc 0 T') (hx : M ≤ |x|)
    (hdiff : DifferentiableAt ℝ (fun s ↦ u s x) t) :
    dt u t x = 0 := by
  have hd : HasDerivWithinAt (fun s ↦ u s x) (dt u t x) (Icc 0 T') t :=
    hdiff.hasDerivAt.hasDerivWithinAt
  have hd0 : HasDerivWithinAt (fun s ↦ u s x) 0 (Icc 0 T') t :=
    (hasDerivWithinAt_const t (Icc 0 T') (0 : ℝ)).congr
      (fun s hs ↦ hsupp s hs x hx) (hsupp t ht x hx)
  exact (uniqueDiffOn_Icc hT' t ht).eq_deriv _ hd hd0

/-- For a `C^2` function with compact spatial support on `I`, at any `t ∈ I` with `0 < t`,
there exists `M > 0` outside which `u`, `dt u`, `dx u`, `riemannR c u`, and `riemannS c u` all
vanish identically, and each spatial slice has compact support. -/
theorem vanishing_and_hasCompactSupport_of_compactSpatialSupport {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {I : Set ℝ} {t : ℝ} (hsupp : HasCompactSpatialSupportOn u I)
    (hu : ∀ s ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry u) (s, x))
    (htI : t ∈ I) (ht : 0 < t) :
    ∃ M : ℝ, 0 < M ∧
      (∀ x : ℝ, M < |x| →
        u t x = 0 ∧ dt u t x = 0 ∧ dx u t x = 0 ∧
        riemannR c u t x = 0 ∧ riemannS c u t x = 0) ∧
      HasCompactSupport (u t) ∧ HasCompactSupport (dt u t) ∧ HasCompactSupport (dx u t) ∧
      HasCompactSupport (riemannR c u t) ∧ HasCompactSupport (riemannS c u t) := by
  obtain ⟨M, hMpos, hM⟩ := hsupp t htI
  have hvan : ∀ x : ℝ, M < |x| →
      u t x = 0 ∧ dt u t x = 0 ∧ dx u t x = 0 ∧
      riemannR c u t x = 0 ∧ riemannS c u t x = 0 := by
    intro x hx
    have hu0 : u t x = 0 := hM t ⟨ht.le, le_rfl⟩ x hx.le
    have hdt0 : dt u t x = 0 :=
      dt_eq_zero_of_abs_ge hM ht ⟨ht.le, le_rfl⟩ hx.le
        (hasDerivAt_dt_of_contDiffAt ((hu t htI x).of_le (by norm_num))).differentiableAt
    have hdx0 : dx u t x = 0 := dx_eq_zero_of_abs_gt hM ⟨ht.le, le_rfl⟩ hx
    exact ⟨hu0, hdt0, hdx0, by rw [riemannR_apply, hdt0, hdx0]; ring,
      by rw [riemannS_apply, hdt0, hdx0]; ring⟩
  have hcs (g : ℝ → ℝ) (hg : ∀ x : ℝ, M < |x| → g x = 0) : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) fun x hx ↦
      abs_le.mp (by by_contra hgt; push Not at hgt; exact hx (hg x hgt))
  exact ⟨M, hMpos, hvan,
    hcs _ (fun x hx ↦ (hvan x hx).1), hcs _ (fun x hx ↦ (hvan x hx).2.1),
    hcs _ (fun x hx ↦ (hvan x hx).2.2.1), hcs _ (fun x hx ↦ (hvan x hx).2.2.2.1),
    hcs _ (fun x hx ↦ (hvan x hx).2.2.2.2)⟩

/-- Scaled initial data (eq. (1.3)):
`u(0, x) = ε φ(x / ε)` and `∂_t u(0, x) = -c(u(0, x)) ∂_x u(0, x)`. -/
def HasScaledInitData (c : ℝ → ℝ) (φ : ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, u 0 x = ε * φ (x / ε) ∧ dt u 0 x = -c (u 0 x) * dx u 0 x

theorem hasScaledInitData_def (c : ℝ → ℝ) (φ : ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) :
    HasScaledInitData c φ ε u =
      (∀ x : ℝ, u 0 x = ε * φ (x / ε) ∧ dt u 0 x = -c (u 0 x) * dx u 0 x) := by rfl

theorem hasScaledInitData_iff (c : ℝ → ℝ) (φ : ℝ → ℝ) (ε : ℝ) (u : ℝ → ℝ → ℝ) :
    HasScaledInitData c φ ε u ↔
      ∀ x : ℝ, u 0 x = ε * φ (x / ε) ∧ dt u 0 x = -c (u 0 x) * dx u 0 x := Iff.rfl

/-- Under scaled initial data, `R(0, x) = 0` identically. -/
theorem riemannR_zero_of_hasScaledInitData {c φ : ℝ → ℝ} {ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hinit : HasScaledInitData c φ ε u) (x : ℝ) :
    riemannR c u 0 x = 0 := by
  rw [riemannR_apply, (hinit x).2]; ring

/-- Under scaled initial data with `ε > 0` and differentiable `φ` at `x / ε`,
`∂_x u(0, x) = φ'(x / ε)`. -/
theorem dx_zero_of_hasScaledInitData {c φ : ℝ → ℝ} {ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hinit : HasScaledInitData c φ ε u) (hε : 0 < ε) {x : ℝ}
    (hφ : DifferentiableAt ℝ φ (x / ε)) :
    dx u 0 x = deriv φ (x / ε) := by
  have hfun : (fun y ↦ u 0 y) = fun y ↦ ε * φ (y / ε) := funext fun y ↦ (hinit y).1
  rw [dx_apply, hfun]
  have hdiv : HasDerivAt (fun y : ℝ ↦ y / ε) (1 / ε) x := by
    simpa using (hasDerivAt_id x).div_const ε
  have hcomp : HasDerivAt (fun y : ℝ ↦ ε * φ (y / ε)) (ε * (deriv φ (x / ε) * (1 / ε))) x :=
    (hφ.hasDerivAt.comp x hdiv).const_mul ε
  rw [hcomp.deriv]; field_simp [hε.ne']

/-- Under scaled initial data with `ε > 0` and differentiable `φ` at `x / ε`,
`S(0, x) = -2 c(ε φ(x / ε)) φ'(x / ε)`. -/
theorem riemannS_zero_of_hasScaledInitData {c φ : ℝ → ℝ} {ε : ℝ} {u : ℝ → ℝ → ℝ}
    (hinit : HasScaledInitData c φ ε u) (hε : 0 < ε) {x : ℝ}
    (hφ : DifferentiableAt ℝ φ (x / ε)) :
    riemannS c u 0 x = -2 * c (ε * φ (x / ε)) * deriv φ (x / ε) := by
  rw [riemannS_apply, (hinit x).2, (hinit x).1, dx_zero_of_hasScaledInitData hinit hε hφ]; ring

/-- Classical lifespan `T^*` of `u` (eq. (1.4)): the supremum in `ℝ≥0∞` of
`T' > 0` such that `|∂_x u| + |∂_t u|` is uniformly bounded on `[0, T'] × ℝ` and `c(u)` has a
uniform positive lower bound on `[0, T'] × ℝ`. -/
def lifespan (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : ℝ≥0∞ :=
  sSup {T : ℝ≥0∞ | ∃ T' : ℝ, T = ENNReal.ofReal T' ∧ 0 < T' ∧
    (∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ x : ℝ, |dx u t x| + |dt u t x| ≤ M) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, δ ≤ c (u t x))}

theorem lifespan_def (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    lifespan c u =
      sSup {T : ℝ≥0∞ | ∃ T' : ℝ, T = ENNReal.ofReal T' ∧ 0 < T' ∧
        (∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ x : ℝ, |dx u t x| + |dt u t x| ≤ M) ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, δ ≤ c (u t x))} := by rfl

/-- If `|∂_x u| + |∂_t u|` is uniformly bounded and `c(u) ≥ δ > 0` on `[0, T'] × ℝ` (`T' > 0`),
then `ENNReal.ofReal T' ≤ lifespan c u`. -/
theorem ofReal_le_lifespan_of_bounds {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T' M δ : ℝ}
    (hT' : 0 < T')
    (hgrad : ∀ t ∈ Icc 0 T', ∀ x : ℝ, |dx u t x| + |dt u t x| ≤ M)
    (hδ : 0 < δ) (hc : ∀ t ∈ Icc 0 T', ∀ x : ℝ, δ ≤ c (u t x)) :
    ENNReal.ofReal T' ≤ lifespan c u :=
  le_sSup ⟨T', rfl, hT', ⟨M, hgrad⟩, ⟨δ, hδ, hc⟩⟩

/-- If `lifespan c u ≤ ENNReal.ofReal T_b` (`0 ≤ T_b`), then `lifespan c u < ⊤` and
`(lifespan c u).toReal ≤ T_b`. -/
theorem lifespan_lt_top_of_le {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T_b : ℝ}
    (hTb : 0 ≤ T_b) (hle : lifespan c u ≤ ENNReal.ofReal T_b) :
    lifespan c u < ⊤ ∧ (lifespan c u).toReal ≤ T_b := by
  refine ⟨lt_of_le_of_lt hle ENNReal.ofReal_lt_top, ?_⟩
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hTb] at h

/-- Upper bound criterion for `lifespan`: if every `T' > 0` witnessing uniform gradient boundedness
and positive wave speed satisfies `T' ≤ T_b`, then `lifespan c u ≤ ENNReal.ofReal T_b`. -/
theorem lifespan_le_ofReal {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T_b : ℝ}
    (hbound : ∀ T' : ℝ, 0 < T' →
      (∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ x : ℝ, |dx u t x| + |dt u t x| ≤ M) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, δ ≤ c (u t x)) →
      T' ≤ T_b) :
    lifespan c u ≤ ENNReal.ofReal T_b := by
  refine sSup_le ?_
  rintro _ ⟨T', rfl, hT', hgrad, hc⟩
  exact ENNReal.ofReal_le_ofReal (hbound T' hT' hgrad hc)

/-- General upper bound criterion for `lifespan`: if every `T' > 0` witnessing uniform gradient
boundedness and positive wave speed satisfies `ENNReal.ofReal T' ≤ T`, then `lifespan c u ≤ T`. -/
theorem lifespan_le_of_forall_bounds {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ≥0∞}
    (hbound : ∀ T' : ℝ, 0 < T' →
      (∃ M : ℝ, ∀ t ∈ Icc 0 T', ∀ x : ℝ, |dx u t x| + |dt u t x| ≤ M) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Icc 0 T', ∀ x : ℝ, δ ≤ c (u t x)) →
      ENNReal.ofReal T' ≤ T) :
    lifespan c u ≤ T := by
  refine sSup_le ?_
  rintro _ ⟨T', rfl, hT', hgrad, hc⟩
  exact hbound T' hT' hgrad hc

end ClassicalSolutions

/-! ### 4. First-order Riemann system (eqs. (2.2) and (1.12)) -/

section FirstOrderSystem

private lemma hasDerivAt_c_u_time {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hc : ContDiffAt ℝ 1 c (u t x)) :
    HasDerivAt (fun s ↦ c (u s x)) (deriv c (u t x) * dt u t x) t :=
  (hc.differentiableAt (by norm_num)).hasDerivAt.comp t
    (hasDerivAt_dt_of_contDiffAt (hu.of_le (by norm_num)))

private lemma hasDerivAt_c_u_space {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hc : ContDiffAt ℝ 1 c (u t x)) :
    HasDerivAt (fun y ↦ c (u t y)) (deriv c (u t x) * dx u t x) x :=
  (hc.differentiableAt (by norm_num)).hasDerivAt.comp x
    (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))

private lemma dt_riemannR_eq {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hc : ContDiffAt ℝ 1 c (u t x)) :
    dt (riemannR c u) t x =
      dtt u t x + deriv c (u t x) * dt u t x * dx u t x + c (u t x) * dtx u t x := by
  have h1 := hasDerivAt_dtt_of_contDiffAt hu
  have h2 := (hasDerivAt_c_u_time hu hc).mul (hasDerivAt_dtx_of_contDiffAt hu)
  have hd : HasDerivAt (fun s ↦ riemannR c u s x)
      (dtt u t x + (deriv c (u t x) * dt u t x * dx u t x + c (u t x) * dtx u t x)) t :=
    h1.add h2
  rw [dt_apply, hd.deriv]; ring

private lemma dx_riemannR_eq {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hc : ContDiffAt ℝ 1 c (u t x)) :
    dx (riemannR c u) t x =
      dxt u t x + deriv c (u t x) * (dx u t x) ^ 2 + c (u t x) * dxx u t x := by
  have h1 := hasDerivAt_dxt_of_contDiffAt hu
  have h2 := (hasDerivAt_c_u_space hu hc).mul (hasDerivAt_dxx_of_contDiffAt hu)
  have hd : HasDerivAt (fun y ↦ riemannR c u t y)
      (dxt u t x + (deriv c (u t x) * dx u t x * dx u t x + c (u t x) * dxx u t x)) x :=
    h1.add h2
  rw [dx_apply, hd.deriv]; ring

private lemma dt_riemannS_eq {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hc : ContDiffAt ℝ 1 c (u t x)) :
    dt (riemannS c u) t x =
      dtt u t x - deriv c (u t x) * dt u t x * dx u t x - c (u t x) * dtx u t x := by
  have h1 := hasDerivAt_dtt_of_contDiffAt hu
  have h2 := (hasDerivAt_c_u_time hu hc).mul (hasDerivAt_dtx_of_contDiffAt hu)
  have hd : HasDerivAt (fun s ↦ riemannS c u s x)
      (dtt u t x - (deriv c (u t x) * dt u t x * dx u t x + c (u t x) * dtx u t x)) t :=
    h1.sub h2
  rw [dt_apply, hd.deriv]; ring

private lemma dx_riemannS_eq {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) (t, x)) (hc : ContDiffAt ℝ 1 c (u t x)) :
    dx (riemannS c u) t x =
      dxt u t x - deriv c (u t x) * (dx u t x) ^ 2 - c (u t x) * dxx u t x := by
  have h1 := hasDerivAt_dxt_of_contDiffAt hu
  have h2 := (hasDerivAt_c_u_space hu hc).mul (hasDerivAt_dxx_of_contDiffAt hu)
  have hd : HasDerivAt (fun y ↦ riemannS c u t y)
      (dxt u t x - (deriv c (u t x) * dx u t x * dx u t x + c (u t x) * dxx u t x)) x :=
    h1.sub h2
  rw [dx_apply, hd.deriv]; ring

/-- First equation of the first-order Riemann system (eq. (2.2)):
`∂_t R - c(u) ∂_x R = (c'(u) / (2 c(u))) (R S - S^2) + λ (c'(u) / (4 c(u))) (R - S)^2`. -/
theorem firstOrder_R {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam I u) {t x : ℝ} (ht : t ∈ I) (hc : c (u t x) ≠ 0) :
    dt (riemannR c u) t x - c (u t x) * dx (riemannR c u) t x =
      deriv c (u t x) / (2 * c (u t x)) *
          (riemannR c u t x * riemannS c u t x - (riemannS c u t x) ^ 2) +
        lam * (deriv c (u t x) / (4 * c (u t x))) *
          (riemannR c u t x - riemannS c u t x) ^ 2 := by
  have hu := hsol.contDiffAt_u t ht x
  have hcc := hsol.contDiffAt_c t ht x
  rw [dt_riemannR_eq hu hcc, dx_riemannR_eq hu hcc, hsol.pde t ht x, dtx_eq_dxt hu]
  simp only [riemannR_apply, riemannS_apply]; field_simp [hc]; ring

/-- Third equation of the first-order Riemann system (eq. (2.2)):
`∂_t S + c(u) ∂_x S = (c'(u) / (2 c(u))) (S R - R^2) + λ (c'(u) / (4 c(u))) (S - R)^2`. -/
theorem firstOrder_S {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam I u) {t x : ℝ} (ht : t ∈ I) (hc : c (u t x) ≠ 0) :
    dt (riemannS c u) t x + c (u t x) * dx (riemannS c u) t x =
      deriv c (u t x) / (2 * c (u t x)) *
          (riemannS c u t x * riemannR c u t x - (riemannR c u t x) ^ 2) +
        lam * (deriv c (u t x) / (4 * c (u t x))) *
          (riemannS c u t x - riemannR c u t x) ^ 2 := by
  have hu := hsol.contDiffAt_u t ht x
  have hcc := hsol.contDiffAt_c t ht x
  rw [dt_riemannS_eq hu hcc, dx_riemannS_eq hu hcc, hsol.pde t ht x, dtx_eq_dxt hu]
  simp only [riemannR_apply, riemannS_apply]; field_simp [hc]; ring

/-- Expanded form of the `R`-equation (eq. (1.12)):
`∂_t R - c(u) ∂_x R = (c'(u) / (4 c(u))) (λ R^2 + 2(1 - λ) R S - (2 - λ) S^2)`. -/
theorem firstOrder_R_expanded {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam I u) {t x : ℝ} (ht : t ∈ I) (hc : c (u t x) ≠ 0) :
    dt (riemannR c u) t x - c (u t x) * dx (riemannR c u) t x =
      deriv c (u t x) / (4 * c (u t x)) *
        (lam * (riemannR c u t x) ^ 2 +
          2 * (1 - lam) * riemannR c u t x * riemannS c u t x -
          (2 - lam) * (riemannS c u t x) ^ 2) := by
  rw [firstOrder_R hsol ht hc]; field_simp [hc]; ring

/-- Expanded form of the `S`-equation (eq. (1.12)):
`∂_t S + c(u) ∂_x S = (c'(u) / (4 c(u))) (λ S^2 + 2(1 - λ) R S - (2 - λ) R^2)`. -/
theorem firstOrder_S_expanded {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam I u) {t x : ℝ} (ht : t ∈ I) (hc : c (u t x) ≠ 0) :
    dt (riemannS c u) t x + c (u t x) * dx (riemannS c u) t x =
      deriv c (u t x) / (4 * c (u t x)) *
        (lam * (riemannS c u t x) ^ 2 +
          2 * (1 - lam) * riemannR c u t x * riemannS c u t x -
          (2 - lam) * (riemannR c u t x) ^ 2) := by
  rw [firstOrder_S hsol ht hc]; field_simp [hc]; ring

end FirstOrderSystem

/-! ### 5. Characteristic curves in time and space variables (eqs. (2.3)–(2.6)) -/

section Characteristics

/-- Forward (`+`) characteristic curve `x_+(t)` on `[a, b]` solving `x_+'(t) = c(u(t, x_+(t)))`
(eq. (2.3)). -/
structure IsPlusChar (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (a b : ℝ) (γ : ℝ → ℝ) : Prop where
  /-- Continuity on `[a, b]`. -/
  continuousOn : ContinuousOn γ (Icc a b)
  /-- Within-interval derivative `γ'(t) = c(u(t, γ(t)))` on `[a, b]`. -/
  hasDerivWithinAt : ∀ t ∈ Icc a b, HasDerivWithinAt γ (c (u t (γ t))) (Icc a b) t

/-- Backward (`-`) characteristic curve `x_-(t)` on `[a, b]` solving `x_-'(t) = -c(u(t, x_-(t)))`
(eq. (2.3)). -/
structure IsMinusChar (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (a b : ℝ) (γ : ℝ → ℝ) : Prop where
  /-- Continuity on `[a, b]`. -/
  continuousOn : ContinuousOn γ (Icc a b)
  /-- Within-interval derivative `γ'(t) = -c(u(t, γ(t)))` on `[a, b]`. -/
  hasDerivWithinAt : ∀ t ∈ Icc a b, HasDerivWithinAt γ (-c (u t (γ t))) (Icc a b) t

/-- Spatial-variable forward characteristic `t_+(y)` on `[x₁, x₂]` solving
`t_+'(y) = 1 / c(u(t_+(y), y))` (eq. (2.4)). -/
structure IsPlusSpaceChar (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) (τ : ℝ → ℝ) : Prop where
  /-- Continuity on `[x₁, x₂]`. -/
  continuousOn : ContinuousOn τ (Icc x₁ x₂)
  /-- Within-interval derivative `τ'(y) = 1 / c(u(τ(y), y))` on `[x₁, x₂]`. -/
  hasDerivWithinAt : ∀ y ∈ Icc x₁ x₂, HasDerivWithinAt τ (1 / c (u (τ y) y)) (Icc x₁ x₂) y

/-- Spatial-variable backward characteristic `t_-(y)` on `[x₁, x₂]` solving
`t_-'(y) = -1 / c(u(t_-(y), y))` (eq. (2.4)). -/
structure IsMinusSpaceChar (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) (τ : ℝ → ℝ) : Prop where
  /-- Continuity on `[x₁, x₂]`. -/
  continuousOn : ContinuousOn τ (Icc x₁ x₂)
  /-- Within-interval derivative `τ'(y) = -1 / c(u(τ(y), y))` on `[x₁, x₂]`. -/
  hasDerivWithinAt : ∀ y ∈ Icc x₁ x₂, HasDerivWithinAt τ (-1 / c (u (τ y) y)) (Icc x₁ x₂) y

theorem isPlusChar_iff (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (a b : ℝ) (γ : ℝ → ℝ) :
    IsPlusChar c u a b γ ↔
      ContinuousOn γ (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt γ (c (u t (γ t))) (Icc a b) t :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem isMinusChar_iff (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (a b : ℝ) (γ : ℝ → ℝ) :
    IsMinusChar c u a b γ ↔
      ContinuousOn γ (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt γ (-c (u t (γ t))) (Icc a b) t :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem isPlusSpaceChar_iff (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) (τ : ℝ → ℝ) :
    IsPlusSpaceChar c u x₁ x₂ τ ↔
      ContinuousOn τ (Icc x₁ x₂) ∧
      ∀ y ∈ Icc x₁ x₂, HasDerivWithinAt τ (1 / c (u (τ y) y)) (Icc x₁ x₂) y :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

theorem isMinusSpaceChar_iff (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) (τ : ℝ → ℝ) :
    IsMinusSpaceChar c u x₁ x₂ τ ↔
      ContinuousOn τ (Icc x₁ x₂) ∧
      ∀ y ∈ Icc x₁ x₂, HasDerivWithinAt τ (-1 / c (u (τ y) y)) (Icc x₁ x₂) y :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Interior derivative of a `+`-characteristic curve at `t ∈ (a, b)`. -/
theorem IsPlusChar.hasDerivAt {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {a b : ℝ} {γ : ℝ → ℝ}
    (hγ : IsPlusChar c u a b γ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt γ (c (u t (γ t))) t :=
  (hγ.hasDerivWithinAt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Interior derivative of a `-`-characteristic curve at `t ∈ (a, b)`. -/
theorem IsMinusChar.hasDerivAt {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {a b : ℝ} {γ : ℝ → ℝ}
    (hγ : IsMinusChar c u a b γ) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt γ (-c (u t (γ t))) t :=
  (hγ.hasDerivWithinAt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Interior derivative of a spatial `+`-characteristic curve at `y ∈ (x₁, x₂)`. -/
theorem IsPlusSpaceChar.hasDerivAt {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x₁ x₂ : ℝ} {τ : ℝ → ℝ}
    (hτ : IsPlusSpaceChar c u x₁ x₂ τ) {y : ℝ} (hy : y ∈ Ioo x₁ x₂) :
    HasDerivAt τ (1 / c (u (τ y) y)) y :=
  (hτ.hasDerivWithinAt y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)

/-- Interior derivative of a spatial `-`-characteristic curve at `y ∈ (x₁, x₂)`. -/
theorem IsMinusSpaceChar.hasDerivAt {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x₁ x₂ : ℝ} {τ : ℝ → ℝ}
    (hτ : IsMinusSpaceChar c u x₁ x₂ τ) {y : ℝ} (hy : y ∈ Ioo x₁ x₂) :
    HasDerivAt τ (-1 / c (u (τ y) y)) y :=
  (hτ.hasDerivWithinAt y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)

/-- Mean-value spatial Lipschitz bound for `x ↦ c(u(t, x))` from a uniform bound on
`|c'(u(t, x)) ∂_x u(t, x)|`. -/
theorem spatial_lipschitz_of_deriv_bound {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {I : Set ℝ} {K : ℝ}
    (hu : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry u) (t, x))
    (hc : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 1 c (u t x))
    (hbound : ∀ t ∈ I, ∀ x : ℝ, |deriv c (u t x) * dx u t x| ≤ K) :
    ∀ t ∈ I, ∀ x y : ℝ, ‖c (u t x) - c (u t y)‖ ≤ K * ‖x - y‖ := by
  intro t ht x y
  have hK : 0 ≤ K := (abs_nonneg _).trans (hbound t ht 0)
  have hdiff : ∀ z : ℝ, HasDerivAt (fun w ↦ c (u t w)) (deriv c (u t z) * dx u t z) z :=
    fun z ↦ hasDerivAt_c_u_space (hu t ht z) (hc t ht z)
  let Knn : NNReal := ⟨K, hK⟩
  have hlip : LipschitzWith Knn (fun w ↦ c (u t w)) :=
    lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hdiff z).differentiableAt) fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, (hdiff z).deriv]
      exact hbound t ht z
  have hdist : dist (c (u t x)) (c (u t y)) ≤ K * dist x y := hlip.dist_le_mul x y
  simpa only [dist_eq_norm] using hdist

/-- Existence of a `+`-characteristic curve through `(t₀, x₀)` on `[a, b]` via `ODE.nonautFlow`. -/
theorem exists_isPlusChar_through {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hcont : ContinuousOn (uncurry fun t x ↦ c (u t x)) (Icc a b ×ˢ univ))
    (hlip : ∀ t ∈ Icc a b, ∀ x y : ℝ, ‖c (u t x) - c (u t y)‖ ≤ K * ‖x - y‖) (x₀ : ℝ) :
    ∃ γ : ℝ → ℝ, IsPlusChar c u a b γ ∧ γ t₀ = x₀ :=
  ⟨ODE.nonautFlow (fun t x ↦ c (u t x)) a b t₀ x₀,
    ⟨ODE.continuousOn_nonautFlow ht₀ hcont hlip x₀,
     fun _ ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hcont hlip x₀ ht⟩,
    ODE.nonautFlow_init _ ht₀ x₀⟩

/-- Existence of a `-`-characteristic curve through `(t₀, x₀)` on `[a, b]` via `ODE.nonautFlow`. -/
theorem exists_isMinusChar_through {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {a b K t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b)
    (hcont : ContinuousOn (uncurry fun t x ↦ c (u t x)) (Icc a b ×ˢ univ))
    (hlip : ∀ t ∈ Icc a b, ∀ x y : ℝ, ‖c (u t x) - c (u t y)‖ ≤ K * ‖x - y‖) (x₀ : ℝ) :
    ∃ γ : ℝ → ℝ, IsMinusChar c u a b γ ∧ γ t₀ = x₀ := by
  have hcont' : ContinuousOn (uncurry fun t x ↦ -c (u t x)) (Icc a b ×ˢ univ) := hcont.neg
  have hlip' : ∀ t ∈ Icc a b, ∀ x y : ℝ, ‖-c (u t x) - -c (u t y)‖ ≤ K * ‖x - y‖ := by
    intro t ht x y
    rw [show -c (u t x) - -c (u t y) = -(c (u t x) - c (u t y)) by ring, norm_neg]
    exact hlip t ht x y
  exact ⟨ODE.nonautFlow (fun t x ↦ -c (u t x)) a b t₀ x₀,
    ⟨ODE.continuousOn_nonautFlow ht₀ hcont' hlip' x₀,
     fun _ ht ↦ ODE.hasDerivWithinAt_nonautFlow ht₀ hcont' hlip' x₀ ht⟩,
    ODE.nonautFlow_init _ ht₀ x₀⟩

/-- Invertibility of a strictly increasing function on `[0, t]` with positive within-interval
derivative `f'`, yielding a continuous inverse `g` on `[f 0, f t]` with
`HasDerivWithinAt g (1 / f' (g y)) (Icc (f 0) (f t)) y`. -/
private lemma exists_inverse_of_strictMono_hasDerivWithinAt {f f' : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hf_cont : ContinuousOn f (Icc 0 t))
    (hf_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (f' s) (Icc 0 t) s)
    (hf'_pos : ∀ s ∈ Icc 0 t, 0 < f' s) :
    ∃ g : ℝ → ℝ,
      f 0 ≤ f t ∧ ContinuousOn g (Icc (f 0) (f t)) ∧ g (f 0) = 0 ∧ g (f t) = t ∧
      (∀ y ∈ Icc (f 0) (f t), g y ∈ Icc 0 t ∧ f (g y) = y) ∧
      (∀ s ∈ Icc 0 t, g (f s) = s) ∧
      (∀ y ∈ Icc (f 0) (f t), HasDerivWithinAt g (1 / f' (g y)) (Icc (f 0) (f t)) y) := by
  classical
  have hmono : StrictMonoOn f (Icc 0 t) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 t) hf_cont
      (fun s hs ↦ (hf_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hf'_pos s (interior_subset hs))
  have hf_le : f 0 ≤ f t := hmono.monotoneOn (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have himg : f '' Icc 0 t = Icc (f 0) (f t) :=
    hf_cont.image_Icc_of_monotoneOn ht hmono.monotoneOn
  let e : Icc (0 : ℝ) t ≃ Icc (f 0) (f t) :=
    Equiv.ofBijective
      (fun s : Icc (0 : ℝ) t ↦ ⟨f s.1, himg ▸ mem_image_of_mem f s.2⟩)
      ⟨fun s₁ s₂ h ↦ Subtype.ext (hmono.injOn s₁.2 s₂.2 (congrArg Subtype.val h)),
       fun y ↦ by
         rcases (himg.symm ▸ y.2 : y.1 ∈ f '' Icc 0 t) with ⟨s, hs, hfs⟩
         exact ⟨⟨s, hs⟩, Subtype.ext hfs⟩⟩
  have he_cont : Continuous e :=
    (hf_cont.comp_continuous continuous_subtype_val fun s ↦ s.2).subtype_mk _
  let hhomeo : Icc (0 : ℝ) t ≃ₜ Icc (f 0) (f t) := he_cont.homeoOfEquivCompactToT2
  let g : ℝ → ℝ := fun y ↦ (hhomeo.symm (projIcc (f 0) (f t) hf_le y)).1
  have hg_cont : ContinuousOn g (Icc (f 0) (f t)) :=
    (continuous_subtype_val.comp (hhomeo.symm.continuous.comp
      (continuous_projIcc (h := hf_le)))).continuousOn
  have hg_mem : ∀ y ∈ Icc (f 0) (f t), g y ∈ Icc 0 t := fun y _ ↦
    (hhomeo.symm (projIcc (f 0) (f t) hf_le y)).2
  have hfg : ∀ y ∈ Icc (f 0) (f t), f (g y) = y := fun y hy ↦ by
    have h1 := congrArg Subtype.val (hhomeo.apply_symm_apply ⟨y, hy⟩)
    change f (hhomeo.symm ⟨y, hy⟩).1 = y at h1
    simpa only [g, projIcc_of_mem hf_le hy] using h1
  have hgf : ∀ s ∈ Icc 0 t, g (f s) = s := fun s hs ↦
    hmono.injOn (hg_mem (f s) (himg ▸ mem_image_of_mem f hs)) hs
      (hfg (f s) (himg ▸ mem_image_of_mem f hs))
  refine ⟨g, hf_le, hg_cont, hgf 0 (left_mem_Icc.mpr ht), hgf t (right_mem_Icc.mpr ht),
    fun y hy ↦ ⟨hg_mem y hy, hfg y hy⟩, hgf, fun y hy ↦ ?_⟩
  have hpos : f' (g y) ≠ 0 := (hf'_pos (g y) (hg_mem y hy)).ne'
  have hfd : HasFDerivWithinAt f
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (f' (g y)) hpos) : ℝ →L[ℝ] ℝ)
      (Icc 0 t) (g y) := hf_deriv (g y) (hg_mem y hy)
  have htend : Tendsto g (𝓝[Icc (f 0) (f t)] y) (𝓝[Icc 0 t] (g y)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g (hg_cont y hy)
      (Eventually.of_forall fun z ↦ (hhomeo.symm (projIcc (f 0) (f t) hf_le z)).2)
  have hev : ∀ᶠ z in 𝓝[Icc (f 0) (f t)] y, f (g z) = z := by
    filter_upwards [self_mem_nhdsWithin] with z hz; exact hfg z hz
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  convert hfd.of_local_left_inverse htend hy hev using 1
  ext; simp [one_div]

/-- Existence of backward `+`- and `-`-characteristics through `(t, x)` (`0 ≤ t ≤ T'`) together
with their spatial parameterizations `t_+` on `[x₁, x]` and `t_-` on `[x, x₂]`
(eqs. (2.3)–(2.4)). -/
theorem exists_plusSpaceChar_and_minusSpaceChar {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {T' K t x : ℝ}
    (ht : t ∈ Icc 0 T')
    (hcont : ContinuousOn (uncurry fun s y ↦ c (u s y)) (Icc 0 T' ×ˢ univ))
    (hlip : ∀ s ∈ Icc 0 T', ∀ y₁ y₂ : ℝ, ‖c (u s y₁) - c (u s y₂)‖ ≤ K * ‖y₁ - y₂‖)
    (hcpos : ∀ s ∈ Icc 0 T', ∀ y : ℝ, 0 < c (u s y)) :
    ∃ xPlus xMinus tPlus tMinus : ℝ → ℝ,
      IsPlusChar c u 0 t xPlus ∧ xPlus t = x ∧
      IsMinusChar c u 0 t xMinus ∧ xMinus t = x ∧
      xPlus 0 ≤ x ∧ x ≤ xMinus 0 ∧
      IsPlusSpaceChar c u (xPlus 0) x tPlus ∧ tPlus (xPlus 0) = 0 ∧ tPlus x = t ∧
      (∀ y ∈ Icc (xPlus 0) x, tPlus y ∈ Icc 0 t ∧ xPlus (tPlus y) = y) ∧
      (∀ s ∈ Icc 0 t, tPlus (xPlus s) = s) ∧
      IsMinusSpaceChar c u x (xMinus 0) tMinus ∧ tMinus x = t ∧ tMinus (xMinus 0) = 0 ∧
      (∀ y ∈ Icc x (xMinus 0), tMinus y ∈ Icc 0 t ∧ xMinus (tMinus y) = y) ∧
      (∀ s ∈ Icc 0 t, tMinus (xMinus s) = s) := by
  have hsub : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hcont_t : ContinuousOn (uncurry fun s y ↦ c (u s y)) (Icc 0 t ×ˢ univ) :=
    hcont.mono (prod_mono_left hsub)
  have hlip_t : ∀ s ∈ Icc 0 t, ∀ y₁ y₂ : ℝ, ‖c (u s y₁) - c (u s y₂)‖ ≤ K * ‖y₁ - y₂‖ :=
    fun s hs ↦ hlip s (hsub hs)
  obtain ⟨xPlus, hxPlus, hxPlus_t⟩ :=
    exists_isPlusChar_through (right_mem_Icc.mpr ht.1) hcont_t hlip_t x
  obtain ⟨xMinus, hxMinus, hxMinus_t⟩ :=
    exists_isMinusChar_through (right_mem_Icc.mpr ht.1) hcont_t hlip_t x
  obtain ⟨tPlus, hx1_le, htPlus_cont, htPlus_0, htPlus_t, htPlus_fg, htPlus_gf, htPlus_d⟩ :=
    exists_inverse_of_strictMono_hasDerivWithinAt ht.1 hxPlus.continuousOn
      hxPlus.hasDerivWithinAt (fun s hs ↦ hcpos s (hsub hs) (xPlus s))
  rw [hxPlus_t] at hx1_le htPlus_cont htPlus_t htPlus_fg htPlus_d
  have htPlus_d' : ∀ y ∈ Icc (xPlus 0) x,
      HasDerivWithinAt tPlus (1 / c (u (tPlus y) y)) (Icc (xPlus 0) x) y := fun y hy ↦ by
    simpa only [(htPlus_fg y hy).2] using htPlus_d y hy
  -- Invert `-xMinus` (strictly increasing with derivative `c(u(s, xMinus s))`).
  have hneg_d : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ -xMinus r) (c (u s (xMinus s))) (Icc 0 t) s := fun s hs ↦ by
    have h := (hxMinus.hasDerivWithinAt s hs).neg
    rw [neg_neg] at h
    exact h
  obtain ⟨gMinus, hneg_le, hgM_cont, hgM_0, hgM_t, hgM_fg, hgM_gf, hgM_d⟩ :=
    exists_inverse_of_strictMono_hasDerivWithinAt ht.1 hxMinus.continuousOn.neg hneg_d
      (fun s hs ↦ hcpos s (hsub hs) (xMinus s))
  change -xMinus 0 ≤ -xMinus t at hneg_le
  change ContinuousOn gMinus (Icc (-xMinus 0) (-xMinus t)) at hgM_cont
  change gMinus (-xMinus 0) = 0 at hgM_0
  change gMinus (-xMinus t) = t at hgM_t
  change ∀ y ∈ Icc (-xMinus 0) (-xMinus t), gMinus y ∈ Icc 0 t ∧ -xMinus (gMinus y) = y at hgM_fg
  change ∀ s ∈ Icc 0 t, gMinus (-xMinus s) = s at hgM_gf
  change ∀ y ∈ Icc (-xMinus 0) (-xMinus t),
    HasDerivWithinAt gMinus (1 / c (u (gMinus y) (xMinus (gMinus y))))
      (Icc (-xMinus 0) (-xMinus t)) y at hgM_d
  rw [hxMinus_t] at hneg_le hgM_cont hgM_t hgM_fg hgM_d
  have hx_le_x2 : x ≤ xMinus 0 := by linarith
  let tMinus : ℝ → ℝ := fun y ↦ gMinus (-y)
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Icc x (xMinus 0)) (Icc (-xMinus 0) (-x)) :=
    fun y hy ↦ ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have htMinus_cont : ContinuousOn tMinus (Icc x (xMinus 0)) :=
    hgM_cont.comp continuousOn_neg hmap
  have htMinus_fg : ∀ y ∈ Icc x (xMinus 0), tMinus y ∈ Icc 0 t ∧ xMinus (tMinus y) = y := by
    intro y hy; have hmem := hgM_fg (-y) (hmap hy); exact ⟨hmem.1, by linarith [hmem.2]⟩
  have htMinus_d : ∀ y ∈ Icc x (xMinus 0),
      HasDerivWithinAt tMinus (-1 / c (u (tMinus y) y)) (Icc x (xMinus 0)) y := by
    intro y hy
    have hcomp : HasDerivWithinAt (fun z ↦ gMinus (-z))
        (1 / c (u (gMinus (-y)) (xMinus (gMinus (-y)))) * -1) (Icc x (xMinus 0)) y :=
      (hgM_d (-y) (hmap hy)).comp y (hasDerivAt_neg y).hasDerivWithinAt hmap
    have hxm : xMinus (tMinus y) = y := (htMinus_fg y hy).2
    have hval : 1 / c (u (gMinus (-y)) (xMinus (gMinus (-y)))) * -1 =
        -1 / c (u (tMinus y) y) := by
      change 1 / c (u (tMinus y) (xMinus (tMinus y))) * -1 = _; rw [hxm]; ring
    rwa [hval] at hcomp
  exact ⟨xPlus, xMinus, tPlus, tMinus,
    hxPlus, hxPlus_t, hxMinus, hxMinus_t, hx1_le, hx_le_x2,
    ⟨htPlus_cont, htPlus_d'⟩, htPlus_0, htPlus_t, htPlus_fg, htPlus_gf,
    ⟨htMinus_cont, htMinus_d⟩, by simpa [tMinus] using hgM_t,
    by simpa [tMinus] using hgM_0, htMinus_fg, fun s hs ↦ hgM_gf s hs⟩

/-- Along a `+`-characteristic `x_+(t)`, `d/dt u(t, x_+(t)) = R(t, x_+(t))`. -/
theorem hasDerivAt_comp_plusChar {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 1 (uncurry u) (t, γ t)) (hγ : HasDerivAt γ (c (u t (γ t))) t) :
    HasDerivAt (fun s ↦ u s (γ s)) (riemannR c u t (γ t)) t := by
  simpa only [riemannR_apply] using hasDerivAt_comp_curve hu hγ

/-- Along a `-`-characteristic `x_-(t)`, `d/dt u(t, x_-(t)) = S(t, x_-(t))`. -/
theorem hasDerivAt_comp_minusChar {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 1 (uncurry u) (t, γ t)) (hγ : HasDerivAt γ (-c (u t (γ t))) t) :
    HasDerivAt (fun s ↦ u s (γ s)) (riemannS c u t (γ t)) t := by
  simpa only [riemannS_apply, neg_mul, sub_eq_add_neg] using hasDerivAt_comp_curve hu hγ

/-- Weighted transport identity for `R` along a `-`-characteristic (eq. (2.5)):
`d/dt (c(u(t, x_-(t)))^((λ - 1)/2) R(t, x_-(t))) = (c' c^((λ - 3)/2) / 4) (λ R^2 - (2 - λ) S^2)`. -/
theorem hasDerivAt_weighted_riemannR_minusChar {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hsol : IsClassicalWaveSol c lam I u) (ht : t ∈ I)
    (hγ : HasDerivAt γ (-c (u t (γ t))) t) (hcpos : 0 < c (u t (γ t))) :
    HasDerivAt (fun s ↦ (c (u s (γ s))) ^ ((lam - 1) / 2) * riemannR c u s (γ s))
      (deriv c (u t (γ t)) * (c (u t (γ t))) ^ ((lam - 3) / 2) / 4 *
        (lam * (riemannR c u t (γ t)) ^ 2 - (2 - lam) * (riemannS c u t (γ t)) ^ 2)) t := by
  set x := γ t
  have hu : ContDiffAt ℝ 2 (uncurry u) (t, x) := hsol.contDiffAt_u t ht x
  have hcc : ContDiffAt ℝ 1 c (u t x) := hsol.contDiffAt_c t ht x
  have hR_d : HasDerivAt (fun s ↦ riemannR c u s (γ s))
      (dt (riemannR c u) t x - c (u t x) * dx (riemannR c u) t x) t := by
    simpa only [neg_mul, sub_eq_add_neg] using hasDerivAt_comp_curve (contDiffAt_riemannR hu hcc) hγ
  have hu_d : HasDerivAt (fun s ↦ u s (γ s)) (riemannS c u t x) t :=
    hasDerivAt_comp_minusChar (hu.of_le (by norm_num)) hγ
  have hc_d : HasDerivAt (fun s ↦ c (u s (γ s))) (deriv c (u t x) * riemannS c u t x) t :=
    (hcc.differentiableAt (by norm_num)).hasDerivAt.comp t hu_d
  have hpow_d : HasDerivAt (fun s ↦ (c (u s (γ s))) ^ ((lam - 1) / 2))
      (((lam - 1) / 2) * (c (u t x)) ^ ((lam - 1) / 2 - 1) *
        (deriv c (u t x) * riemannS c u t x)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_rpow_const (Or.inl hcpos.ne') (p := (lam - 1) / 2)) hc_d
  have hprod : HasDerivAt (fun s ↦ (c (u s (γ s))) ^ ((lam - 1) / 2) * riemannR c u s (γ s)) _ t :=
    hpow_d.mul hR_d
  convert hprod using 1
  rw [firstOrder_R_expanded hsol ht hcpos.ne']
  have hexp1 : (lam - 1) / 2 - 1 = (lam - 3) / 2 := by ring
  have hexp2 : (c (u t x)) ^ ((lam - 1) / 2) = (c (u t x)) ^ ((lam - 3) / 2) * c (u t x) := by
    conv_lhs => rw [show (lam - 1) / 2 = (lam - 3) / 2 + 1 by ring]
    rw [Real.rpow_add hcpos, Real.rpow_one]
  rw [hexp1, hexp2]; field_simp [hcpos.ne']; ring

/-- Weighted transport identity for `S` along a `+`-characteristic (eq. (2.6)):
`d/dt (c(u(t, x_+(t)))^((λ - 1)/2) S(t, x_+(t))) = (c' c^((λ - 3)/2) / 4) (λ S^2 - (2 - λ) R^2)`. -/
theorem hasDerivAt_weighted_riemannS_plusChar {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hsol : IsClassicalWaveSol c lam I u) (ht : t ∈ I)
    (hγ : HasDerivAt γ (c (u t (γ t))) t) (hcpos : 0 < c (u t (γ t))) :
    HasDerivAt (fun s ↦ (c (u s (γ s))) ^ ((lam - 1) / 2) * riemannS c u s (γ s))
      (deriv c (u t (γ t)) * (c (u t (γ t))) ^ ((lam - 3) / 2) / 4 *
        (lam * (riemannS c u t (γ t)) ^ 2 - (2 - lam) * (riemannR c u t (γ t)) ^ 2)) t := by
  set x := γ t
  have hu : ContDiffAt ℝ 2 (uncurry u) (t, x) := hsol.contDiffAt_u t ht x
  have hcc : ContDiffAt ℝ 1 c (u t x) := hsol.contDiffAt_c t ht x
  have hS_d : HasDerivAt (fun s ↦ riemannS c u s (γ s))
      (dt (riemannS c u) t x + c (u t x) * dx (riemannS c u) t x) t :=
    hasDerivAt_comp_curve (contDiffAt_riemannS hu hcc) hγ
  have hu_d : HasDerivAt (fun s ↦ u s (γ s)) (riemannR c u t x) t :=
    hasDerivAt_comp_plusChar (hu.of_le (by norm_num)) hγ
  have hc_d : HasDerivAt (fun s ↦ c (u s (γ s))) (deriv c (u t x) * riemannR c u t x) t :=
    (hcc.differentiableAt (by norm_num)).hasDerivAt.comp t hu_d
  have hpow_d : HasDerivAt (fun s ↦ (c (u s (γ s))) ^ ((lam - 1) / 2))
      (((lam - 1) / 2) * (c (u t x)) ^ ((lam - 1) / 2 - 1) *
        (deriv c (u t x) * riemannR c u t x)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_rpow_const (Or.inl hcpos.ne') (p := (lam - 1) / 2)) hc_d
  have hprod : HasDerivAt (fun s ↦ (c (u s (γ s))) ^ ((lam - 1) / 2) * riemannS c u s (γ s)) _ t :=
    hpow_d.mul hS_d
  convert hprod using 1
  rw [firstOrder_S_expanded hsol ht hcpos.ne']
  have hexp1 : (lam - 1) / 2 - 1 = (lam - 3) / 2 := by ring
  have hexp2 : (c (u t x)) ^ ((lam - 1) / 2) = (c (u t x)) ^ ((lam - 3) / 2) * c (u t x) := by
    conv_lhs => rw [show (lam - 1) / 2 = (lam - 3) / 2 + 1 by ring]
    rw [Real.rpow_add hcpos, Real.rpow_one]
  rw [hexp1, hexp2]; field_simp [hcpos.ne']; ring

end Characteristics

/-! ### 6. Sign preservation (Lemma 2.1) -/

section SignPreservation

/-- Pure ODE comparison for Lemma 2.1: if `y` is continuous on `[0, t]` (`0 ≤ t`), satisfies
`y'(s) ≤ M * (y s)^2` on `(0, t)` with `0 ≤ M`, and `y 0 ≤ 0`, then `y s ≤ 0` on `[0, t]`. -/
private lemma nonpos_of_deriv_le_const_mul_sq {y y' : ℝ → ℝ} {M t : ℝ}
    (hM : 0 ≤ M)
    (hy_cont : ContinuousOn y (Icc 0 t))
    (hy_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt y (y' s) s)
    (hy_ineq : ∀ s ∈ Ioo 0 t, y' s ≤ M * (y s) ^ 2)
    (hy0 : y 0 ≤ 0) :
    ∀ s ∈ Icc 0 t, y s ≤ 0 := by
  intro s hs
  by_contra hpos
  push Not at hpos
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.image_of_continuousOn hy_cont.norm).isBounded.subset_closedBall 0
  have hB_bound : ∀ r ∈ Icc 0 t, |y r| ≤ B := fun r hr ↦ by
    have hmem := hB (mem_image_of_mem (fun z ↦ ‖y z‖) hr)
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
      Real.norm_eq_abs] at hmem
  let S : Set ℝ := Icc 0 s ∩ y ⁻¹' Iic 0
  have hy_cont_s : ContinuousOn y (Icc 0 s) := hy_cont.mono (Icc_subset_Icc_right hs.2)
  have hS_closed : IsClosed S :=
    hy_cont_s.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr hs.1, hy0⟩
  have hS_bdd : BddAbove S := ⟨s, fun _ hr ↦ hr.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < s := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦ by
    have : y s ≤ 0 := heq ▸ hs₀_mem.2; linarith
  have hy_gt : ∀ r ∈ Ioc s₀ s, 0 < y r := fun r hr ↦ by
    by_contra hle; push Not at hle
    exact (le_csSup hS_bdd ⟨⟨hs₀_mem.1.1.trans hr.1.le, hr.2⟩, hle⟩).not_gt hr.1
  have htend : Tendsto y (𝓝[>] s₀) (𝓝 (y s₀)) :=
    ((hy_cont_s s₀ hs₀_mem.1).mono fun (r : ℝ) (hr : r ∈ Ioc s₀ s) ↦
      (⟨hs₀_mem.1.1.trans hr.1.le, hr.2⟩ : r ∈ Icc 0 s)).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Ioc_mem_nhdsGT hs₀_lt))
  have hys₀ : y s₀ = 0 := le_antisymm hs₀_mem.2 <| ge_of_tendsto htend <| by
    filter_upwards [Ioc_mem_nhdsGT hs₀_lt] with r hr; exact (hy_gt r hr).le
  let K : ℝ := M * B
  let g : ℝ → ℝ := fun r ↦ Real.exp (-K * r) * y r
  have hg_cont : ContinuousOn g (Icc s₀ s) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (hy_cont.mono fun r hr ↦ ⟨hs₀_mem.1.1.trans hr.1, hr.2.trans hs.2⟩)
  have hg_anti : AntitoneOn g (Icc s₀ s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ s) hg_cont
      (f' := fun r ↦ Real.exp (-K * r) * -K * y r + Real.exp (-K * r) * y' r) ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      have hr0t : r ∈ Ioo 0 t := ⟨hs₀_mem.1.1.trans_lt hr.1, hr.2.trans_le hs.2⟩
      have he : HasDerivAt (fun z ↦ Real.exp (-K * z)) (Real.exp (-K * r) * -K) r := by
        have hlin : HasDerivAt (fun z ↦ -K * z) (-K) r := by
          simpa using (hasDerivAt_id r).const_mul (-K)
        exact hlin.exp
      exact (he.mul (hy_deriv r hr0t)).hasDerivWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hr0t : r ∈ Ioo 0 t := ⟨hs₀_mem.1.1.trans_lt hr.1, hr.2.trans_le hs.2⟩
      have hyr_pos : 0 < y r := hy_gt r ⟨hr.1, hr.2.le⟩
      have hyr_le : y r ≤ B := (le_abs_self _).trans (hB_bound r (Ioo_subset_Icc_self hr0t))
      have hsq_le : M * (y r) ^ 2 ≤ K * y r := by
        have h1 : (y r) ^ 2 ≤ B * y r := by nlinarith [sq (y r)]
        dsimp only [K]
        calc M * (y r) ^ 2 ≤ M * (B * y r) := mul_le_mul_of_nonneg_left h1 hM
          _ = M * B * y r := by ring
      have hdiff_nonpos : y' r - K * y r ≤ 0 := by linarith [hy_ineq r hr0t]
      have hval : Real.exp (-K * r) * -K * y r + Real.exp (-K * r) * y' r =
          Real.exp (-K * r) * (y' r - K * y r) := by ring
      rw [hval]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hdiff_nonpos
  have hgs_le := hg_anti (left_mem_Icc.mpr hs₀_lt.le) (right_mem_Icc.mpr hs₀_lt.le) hs₀_lt.le
  have hgs₀ : g s₀ = 0 := by simp [g, hys₀]
  have hgs_pos : 0 < g s := mul_pos (Real.exp_pos _) hpos
  linarith

/-- Shared sign-preservation core along a characteristic curve `γ` for a continuous function
`w` satisfying the weighted Riccati inequality `(c^((λ-1)/2) w)' ≤ (c' c^((λ-3)/2) / 4) λ w^2`. -/
private lemma riemann_nonpos_along_char_aux {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {γ w w' : ℝ → ℝ} {t : ℝ}
    (hsol : IsClassicalWaveSol c lam I u) (ht : 0 ≤ t) (hsub : Icc 0 t ⊆ I) (hlam0 : 0 ≤ lam)
    (hγ_cont : ContinuousOn γ (Icc 0 t)) (hw_cont : ContinuousOn w (Icc 0 t))
    (hcpos : ∀ s ∈ Icc 0 t, 0 < c (u s (γ s)))
    (hc'_nonneg : ∀ s ∈ Icc 0 t, 0 ≤ deriv c (u s (γ s)))
    (hy_deriv : ∀ s ∈ Ioo 0 t,
      HasDerivAt (fun r ↦ (c (u r (γ r))) ^ ((lam - 1) / 2) * w r) (w' s) s)
    (hy_ineq : ∀ s ∈ Ioo 0 t,
      w' s ≤ deriv c (u s (γ s)) * (c (u s (γ s))) ^ ((lam - 3) / 2) / 4 * (lam * (w s) ^ 2))
    (hw0 : w 0 ≤ 0) :
    w t ≤ 0 := by
  let y : ℝ → ℝ := fun s ↦ (c (u s (γ s))) ^ ((lam - 1) / 2) * w s
  let a : ℝ → ℝ := fun s ↦ lam * deriv c (u s (γ s)) * (c (u s (γ s))) ^ (-(lam + 1) / 2) / 4
  have hcu_cont : ContinuousOn (fun s ↦ c (u s (γ s))) (Icc 0 t) :=
    (hsol.continuousOn_c_comp.mono (prod_mono_left hsub)).comp
      (continuousOn_id.prodMk hγ_cont) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hy_cont : ContinuousOn y (Icc 0 t) :=
    (hcu_cont.rpow_const fun s hs ↦ Or.inl (hcpos s hs).ne').mul hw_cont
  have ha_cont : ContinuousOn a (Icc 0 t) := by
    have hc'_cont : ContinuousOn (fun s ↦ deriv c (u s (γ s))) (Icc 0 t) := by
      have hcd : ContinuousOn (fun p : ℝ × ℝ ↦ deriv c (uncurry u p)) (Icc 0 t ×ˢ univ) :=
        fun p hp ↦ ContinuousAt.continuousWithinAt <|
          ContinuousAt.comp (g := deriv c) (f := uncurry u)
            ((hsol.contDiffAt_c p.1 (hsub hp.1) p.2).derivWithin (m := 0)
              (by norm_num)).continuousAt
            (hsol.contDiffAt_u p.1 (hsub hp.1) p.2).continuousAt
      exact hcd.comp (continuousOn_id.prodMk hγ_cont) fun s hs ↦ ⟨hs, mem_univ _⟩
    exact (((continuousOn_const.mul hc'_cont).mul
      (hcu_cont.rpow_const fun s hs ↦ Or.inl (hcpos s hs).ne')).div_const 4)
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn ha_cont).isBounded.subset_closedBall 0
  have hM_bound : ∀ s ∈ Icc 0 t, a s ≤ M := fun s hs ↦ by
    have hmem := hM (mem_image_of_mem a hs)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    exact (le_abs_self _).trans hmem
  have ha0 : 0 ≤ a 0 := by
    have h1 := hc'_nonneg 0 (left_mem_Icc.mpr ht)
    have h2 := (Real.rpow_pos_of_pos (hcpos 0 (left_mem_Icc.mpr ht)) (-(lam + 1) / 2)).le
    dsimp only [a]; positivity
  have hM_nonneg : 0 ≤ M := ha0.trans (hM_bound 0 (left_mem_Icc.mpr ht))
  have hy_nonpos : y t ≤ 0 := by
    refine nonpos_of_deriv_le_const_mul_sq hM_nonneg hy_cont hy_deriv (fun s hs ↦ ?_)
      (mul_nonpos_of_nonneg_of_nonpos
        (Real.rpow_pos_of_pos (hcpos 0 (left_mem_Icc.mpr ht)) _).le hw0)
      t (right_mem_Icc.mpr ht)
    have hs_cc : s ∈ Icc 0 t := Ioo_subset_Icc_self hs
    have hcp : 0 < c (u s (γ s)) := hcpos s hs_cc
    have hpow : (c (u s (γ s))) ^ ((lam - 3) / 2) =
        (c (u s (γ s))) ^ (-(lam + 1) / 2) * ((c (u s (γ s))) ^ ((lam - 1) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((c (u s (γ s))) ^ ((lam - 1) / 2)) 2,
        ← Real.rpow_mul hcp.le, ← Real.rpow_add hcp]
      congr 1; push_cast; ring
    have heq : deriv c (u s (γ s)) * (c (u s (γ s))) ^ ((lam - 3) / 2) / 4 *
        (lam * (w s) ^ 2) = a s * (y s) ^ 2 := by
      dsimp only [a, y]; rw [hpow]; ring
    exact (hy_ineq s hs).trans (heq ▸ mul_le_mul_of_nonneg_right (hM_bound s hs_cc) (sq_nonneg _))
  exact nonpos_of_mul_nonpos_right hy_nonpos
    (Real.rpow_pos_of_pos (hcpos t (right_mem_Icc.mpr ht)) _)

/-- Sign preservation for `R` along a `-`-characteristic curve `γ` on `[0, t]`: if `0 ≤ λ ≤ 2`,
`c(u) > 0`, `c'(u) ≥ 0` along `γ`, and `R(0, γ 0) ≤ 0`, then `R(t, γ t) ≤ 0`. -/
theorem riemannR_nonpos_along_minusChar {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hsol : IsClassicalWaveSol c lam I u) (ht : 0 ≤ t) (hsub : Icc 0 t ⊆ I)
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (hγ : IsMinusChar c u 0 t γ)
    (hcpos : ∀ s ∈ Icc 0 t, 0 < c (u s (γ s)))
    (hc'_nonneg : ∀ s ∈ Icc 0 t, 0 ≤ deriv c (u s (γ s)))
    (hR0 : riemannR c u 0 (γ 0) ≤ 0) :
    riemannR c u t (γ t) ≤ 0 := by
  have hR_base : ContinuousOn (uncurry (riemannR c u)) (Icc 0 t ×ˢ univ) := fun p hp ↦
    (contDiffAt_riemannR (hsol.contDiffAt_u p.1 (hsub hp.1) p.2)
      (hsol.contDiffAt_c p.1 (hsub hp.1) p.2)).continuousAt.continuousWithinAt
  have hR_cont : ContinuousOn (fun s ↦ riemannR c u s (γ s)) (Icc 0 t) :=
    hR_base.comp (continuousOn_id.prodMk hγ.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
  refine riemann_nonpos_along_char_aux (w := fun s ↦ riemannR c u s (γ s))
    hsol ht hsub hlam0 hγ.continuousOn hR_cont hcpos hc'_nonneg
    (fun s hs ↦ hasDerivAt_weighted_riemannR_minusChar hsol (hsub (Ioo_subset_Icc_self hs))
      (hγ.hasDerivAt hs) (hcpos s (Ioo_subset_Icc_self hs))) (fun s hs ↦ ?_) hR0
  have hs_cc := Ioo_subset_Icc_self hs
  have hc' := hc'_nonneg s hs_cc
  have hrp := (Real.rpow_pos_of_pos (hcpos s hs_cc) ((lam - 3) / 2)).le
  have hterm : 0 ≤ (2 - lam) * (riemannS c u s (γ s)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Sign preservation for `S` along a `+`-characteristic curve `γ` on `[0, t]`: if `0 ≤ λ ≤ 2`,
`c(u) > 0`, `c'(u) ≥ 0` along `γ`, and `S(0, γ 0) ≤ 0`, then `S(t, γ t) ≤ 0`. -/
theorem riemannS_nonpos_along_plusChar {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {γ : ℝ → ℝ} {t : ℝ}
    (hsol : IsClassicalWaveSol c lam I u) (ht : 0 ≤ t) (hsub : Icc 0 t ⊆ I)
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2) (hγ : IsPlusChar c u 0 t γ)
    (hcpos : ∀ s ∈ Icc 0 t, 0 < c (u s (γ s)))
    (hc'_nonneg : ∀ s ∈ Icc 0 t, 0 ≤ deriv c (u s (γ s)))
    (hS0 : riemannS c u 0 (γ 0) ≤ 0) :
    riemannS c u t (γ t) ≤ 0 := by
  have hS_base : ContinuousOn (uncurry (riemannS c u)) (Icc 0 t ×ˢ univ) := fun p hp ↦
    (contDiffAt_riemannS (hsol.contDiffAt_u p.1 (hsub hp.1) p.2)
      (hsol.contDiffAt_c p.1 (hsub hp.1) p.2)).continuousAt.continuousWithinAt
  have hS_cont : ContinuousOn (fun s ↦ riemannS c u s (γ s)) (Icc 0 t) :=
    hS_base.comp (continuousOn_id.prodMk hγ.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
  refine riemann_nonpos_along_char_aux (w := fun s ↦ riemannS c u s (γ s))
    hsol ht hsub hlam0 hγ.continuousOn hS_cont hcpos hc'_nonneg
    (fun s hs ↦ hasDerivAt_weighted_riemannS_plusChar hsol (hsub (Ioo_subset_Icc_self hs))
      (hγ.hasDerivAt hs) (hcpos s (Ioo_subset_Icc_self hs))) (fun s hs ↦ ?_) hS0
  have hs_cc := Ioo_subset_Icc_self hs
  have hc' := hc'_nonneg s hs_cc
  have hrp := (Real.rpow_pos_of_pos (hcpos s hs_cc) ((lam - 3) / 2)).le
  have hterm : 0 ≤ (2 - lam) * (riemannR c u s (γ s)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Lemma 2.1, `R`-part**: if `0 ≤ λ ≤ 2`, `u` is a classical wave solution on
`[0, T)` with `c(u) > 0`, `c'(u) ≥ 0`, locally uniform spatial Lipschitz speed `x ↦ c(u(s, x))`
on each `[0, t]`, and `R(0, y) ≤ 0` for all `y ∈ ℝ`, then `R(t, x) ≤ 0` for all
`(t, x) ∈ [0, T) × ℝ`. -/
theorem riemannR_nonpos_of_init_nonpos {c : ℝ → ℝ} {lam T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2)
    (hcpos : ∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 < c (u t x))
    (hc'_nonneg : ∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 ≤ deriv c (u t x))
    (hlip : ∀ t ∈ Ico 0 T, ∃ K : ℝ,
      ∀ s ∈ Icc 0 t, ∀ x y : ℝ, ‖c (u s x) - c (u s y)‖ ≤ K * ‖x - y‖)
    (hR0 : ∀ y : ℝ, riemannR c u 0 y ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x : ℝ, riemannR c u t x ≤ 0 := by
  intro t ht x
  obtain ⟨K, hK⟩ := hlip t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  obtain ⟨γ, hγ, hγt⟩ := exists_isMinusChar_through (right_mem_Icc.mpr ht.1)
    (hsol.continuousOn_c_comp.mono (prod_mono_left hsub)) hK x
  have hres := riemannR_nonpos_along_minusChar hsol ht.1 hsub hlam0 hlam2 hγ
    (fun s hs ↦ hcpos s (hsub hs) (γ s)) (fun s hs ↦ hc'_nonneg s (hsub hs) (γ s)) (hR0 (γ 0))
  rwa [hγt] at hres

/-- **Lemma 2.1, `S`-part**: if `0 ≤ λ ≤ 2`, `u` is a classical wave solution on
`[0, T)` with `c(u) > 0`, `c'(u) ≥ 0`, locally uniform spatial Lipschitz speed `x ↦ c(u(s, x))`
on each `[0, t]`, and `S(0, y) ≤ 0` for all `y ∈ ℝ`, then `S(t, x) ≤ 0` for all
`(t, x) ∈ [0, T) × ℝ`. -/
theorem riemannS_nonpos_of_init_nonpos {c : ℝ → ℝ} {lam T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2)
    (hcpos : ∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 < c (u t x))
    (hc'_nonneg : ∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 ≤ deriv c (u t x))
    (hlip : ∀ t ∈ Ico 0 T, ∃ K : ℝ,
      ∀ s ∈ Icc 0 t, ∀ x y : ℝ, ‖c (u s x) - c (u s y)‖ ≤ K * ‖x - y‖)
    (hS0 : ∀ y : ℝ, riemannS c u 0 y ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x : ℝ, riemannS c u t x ≤ 0 := by
  intro t ht x
  obtain ⟨K, hK⟩ := hlip t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  obtain ⟨γ, hγ, hγt⟩ := exists_isPlusChar_through (right_mem_Icc.mpr ht.1)
    (hsol.continuousOn_c_comp.mono (prod_mono_left hsub)) hK x
  have hres := riemannS_nonpos_along_plusChar hsol ht.1 hsub hlam0 hlam2 hγ
    (fun s hs ↦ hcpos s (hsub hs) (γ s)) (fun s hs ↦ hc'_nonneg s (hsub hs) (γ s)) (hS0 (γ 0))
  rwa [hγt] at hres

/-- Locally uniform spatial Lipschitz bound on `x ↦ c(u(s, x))` derived automatically from
`HasCompactSpatialSupportOn u (Ico 0 T)`. -/
theorem spatial_lipschitz_of_compactSpatialSupport {c : ℝ → ℝ} {lam T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (hsupp : HasCompactSpatialSupportOn u (Ico 0 T)) :
    ∀ t ∈ Ico 0 T, ∃ K : ℝ,
      ∀ s ∈ Icc 0 t, ∀ x y : ℝ, ‖c (u s x) - c (u s y)‖ ≤ K * ‖x - y‖ := by
  intro t ht
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp t ht
  let M : ℝ := M₀ + 1
  have hsub : Icc 0 t ⊆ Ico 0 T := Icc_subset_Ico_right ht.2
  have hcont_c'_univ :
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv c (u q.1 q.2)) (Icc 0 t ×ˢ univ) := by
    intro q hq
    have hcd : ContDiffAt ℝ 1 c (u q.1 q.2) := hsol.contDiffAt_c q.1 (hsub hq.1) q.2
    have hcont_deriv : ContinuousAt (deriv c) (u q.1 q.2) := by
      have h0 : ContDiffAt ℝ 0 (deriv c) (u q.1 q.2) := hcd.derivWithin (by norm_num)
      exact h0.continuousAt
    have hu_cwa : ContinuousWithinAt (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc 0 t ×ˢ univ) q :=
      (continuousOn_uncurry_of_contDiffAt (fun s hs y ↦ hsol.contDiffAt_u s (hsub hs) y)) q hq
    exact hcont_deriv.tendsto.comp hu_cwa
  have hcont_c' :
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv c (u q.1 q.2)) (Icc 0 t ×ˢ Icc (-M) M) :=
    hcont_c'_univ.mono (prod_mono_right (subset_univ _))
  have hcont_dx : ContinuousOn (fun q : ℝ × ℝ ↦ dx u q.1 q.2) (Icc 0 t ×ˢ Icc (-M) M) :=
    (continuousOn_uncurry_dx_of_contDiffAt (fun s hs y ↦ hsol.contDiffAt_u s (hsub hs) y)).mono
      (prod_mono_right (subset_univ _))
  have hcont_prod :
      ContinuousOn (fun q : ℝ × ℝ ↦ |deriv c (u q.1 q.2) * dx u q.1 q.2|)
        (Icc 0 t ×ˢ Icc (-M) M) := (hcont_c'.mul hcont_dx).abs
  obtain ⟨B, hB⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      hcont_prod).isBounded.subset_closedBall 0
  refine ⟨max B 0, spatial_lipschitz_of_deriv_bound
    (fun s hs y ↦ hsol.contDiffAt_u s (hsub hs) y)
    (fun s hs y ↦ hsol.contDiffAt_c s (hsub hs) y) fun s hs y ↦ ?_⟩
  by_cases hy : y ∈ Icc (-M) M
  · have hmem := hB (mem_image_of_mem (fun q : ℝ × ℝ ↦ |deriv c (u q.1 q.2) * dx u q.1 q.2|)
      (⟨hs, hy⟩ : (s, y) ∈ Icc 0 t ×ˢ Icc (-M) M))
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (abs_nonneg _)] at hmem
    exact hmem.trans (le_max_left _ _)
  · have hy_gt : M₀ < |y| := by
      have hnot : ¬ |y| ≤ M := fun h ↦ hy (abs_le.mp h)
      linarith [not_le.mp hnot]
    have hdx0 : dx u s y = 0 := dx_eq_zero_of_abs_gt hM₀ hs hy_gt
    rw [hdx0, mul_zero, abs_zero]
    exact le_max_right _ _

/-- **Lemma 2.1, `R`-part (compactly supported version)**: derives spatial Lipschitz continuity
of `x ↦ c(u(s, x))` automatically from `HasCompactSpatialSupportOn u (Ico 0 T)`. -/
theorem riemannR_nonpos_of_compactSupport {c : ℝ → ℝ} {lam T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (hsupp : HasCompactSpatialSupportOn u (Ico 0 T))
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2)
    (hcpos : ∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 < c (u t x))
    (hc'_nonneg : ∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 ≤ deriv c (u t x))
    (hR0 : ∀ y : ℝ, riemannR c u 0 y ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x : ℝ, riemannR c u t x ≤ 0 :=
  riemannR_nonpos_of_init_nonpos hsol hlam0 hlam2 hcpos hc'_nonneg
    (spatial_lipschitz_of_compactSpatialSupport hsol hsupp) hR0

/-- **Lemma 2.1, `S`-part (compactly supported version)**: derives spatial Lipschitz continuity
of `x ↦ c(u(s, x))` automatically from `HasCompactSpatialSupportOn u (Ico 0 T)`. -/
theorem riemannS_nonpos_of_compactSupport {c : ℝ → ℝ} {lam T : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (hsupp : HasCompactSpatialSupportOn u (Ico 0 T))
    (hlam0 : 0 ≤ lam) (hlam2 : lam ≤ 2)
    (hcpos : ∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 < c (u t x))
    (hc'_nonneg : ∀ t ∈ Ico 0 T, ∀ x : ℝ, 0 ≤ deriv c (u t x))
    (hS0 : ∀ y : ℝ, riemannS c u 0 y ≤ 0) :
    ∀ t ∈ Ico 0 T, ∀ x : ℝ, riemannS c u t x ≤ 0 :=
  riemannS_nonpos_of_init_nonpos hsol hlam0 hlam2 hcpos hc'_nonneg
    (spatial_lipschitz_of_compactSpatialSupport hsol hsupp) hS0

end SignPreservation

/-! ### 7. Non-vacuity witness: constant-speed traveling wave -/

section Witness

/-- **Non-vacuity witness**: for constant wave speed `c ≡ c₀` and any `C^2` profile
`g : ℝ → ℝ`, the right-moving traveling wave `u(t, x) = g(x - c₀ t)` is a global classical
solution on `univ` for every parameter `λ`, with `R ≡ 0` and `S(t, x) = -2 c₀ g'(x - c₀ t)`. -/
theorem isClassicalWaveSol_const_travelingWave {c₀ lam : ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) :
    let u : ℝ → ℝ → ℝ := fun t x ↦ g (x - c₀ * t)
    IsClassicalWaveSol (fun _ ↦ c₀) lam univ u ∧
    (∀ t x : ℝ, riemannR (fun _ ↦ c₀) u t x = 0) ∧
    (∀ t x : ℝ, riemannS (fun _ ↦ c₀) u t x = -2 * c₀ * deriv g (x - c₀ * t)) := by
  intro u
  have hdt : ∀ t x : ℝ, dt u t x = -c₀ * deriv g (x - c₀ * t) := fun t x ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ x - c₀ * s) (-c₀) t := by
      simpa using ((hasDerivAt_id t).const_mul c₀).const_sub x
    have hd : HasDerivAt (fun s ↦ u s x) (deriv g (x - c₀ * t) * -c₀) t :=
      HasDerivAt.comp t (hg.differentiable (by norm_num) (x - c₀ * t)).hasDerivAt hlin
    rw [dt_apply, hd.deriv]; ring
  have hdx : ∀ t x : ℝ, dx u t x = deriv g (x - c₀ * t) := fun t x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ y - c₀ * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c₀ * t)
    have hd : HasDerivAt (fun y ↦ u t y) (deriv g (x - c₀ * t) * 1) x :=
      HasDerivAt.comp x (hg.differentiable (by norm_num) (x - c₀ * t)).hasDerivAt hlin
    rw [dx_apply, hd.deriv]; ring
  have hg' : Differentiable ℝ (deriv g) :=
    (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hdtt : ∀ t x : ℝ, dtt u t x = c₀ ^ 2 * deriv (deriv g) (x - c₀ * t) := fun t x ↦ by
    have hfun : (fun s ↦ dt u s x) = fun s ↦ -c₀ * deriv g (x - c₀ * s) := funext fun s ↦ hdt s x
    have hlin : HasDerivAt (fun s : ℝ ↦ x - c₀ * s) (-c₀) t := by
      simpa using ((hasDerivAt_id t).const_mul c₀).const_sub x
    have hd : HasDerivAt (fun s ↦ -c₀ * deriv g (x - c₀ * s))
        (-c₀ * (deriv (deriv g) (x - c₀ * t) * -c₀)) t :=
      (HasDerivAt.comp t (hg' (x - c₀ * t)).hasDerivAt hlin).const_mul (-c₀)
    rw [dtt_apply, dt_apply, hfun, hd.deriv]; ring
  have hdxx : ∀ t x : ℝ, dxx u t x = deriv (deriv g) (x - c₀ * t) := fun t x ↦ by
    have hfun : (fun y ↦ dx u t y) = fun y ↦ deriv g (y - c₀ * t) := funext fun y ↦ hdx t y
    have hlin : HasDerivAt (fun y : ℝ ↦ y - c₀ * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c₀ * t)
    have hd : HasDerivAt (fun y ↦ deriv g (y - c₀ * t)) (deriv (deriv g) (x - c₀ * t) * 1) x :=
      HasDerivAt.comp (h₂ := deriv g) x (hg' (x - c₀ * t)).hasDerivAt hlin
    rw [dxx_apply, dx_apply, hfun, hd.deriv]; ring
  have hu_cd : ContDiff ℝ 2 (uncurry u) :=
    hg.comp (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  refine ⟨⟨fun t _ x ↦ hu_cd.contDiffAt, fun _ _ _ ↦ contDiffAt_const, fun t _ x ↦ ?_⟩,
    fun t x ↦ ?_, fun t x ↦ ?_⟩
  · rw [hdtt, hdxx, deriv_const]; ring
  · rw [riemannR_apply, hdt, hdx]; ring
  · rw [riemannS_apply, hdt, hdx]; ring

end Witness

end Papers.arxiv_2203_04807
