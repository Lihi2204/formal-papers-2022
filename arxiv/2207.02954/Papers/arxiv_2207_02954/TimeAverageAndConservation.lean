module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2207_02954.ElementCorrection
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Discrete RKFR, Lax–Wendroff Time-Averaged Flux, and Conservation

Semi-discrete Runge–Kutta flux reconstruction (RKFR), time-averaged Taylor flux representation and
Cauchy–Kowalevski PDE derivative commutation, single-step Lax–Wendroff flux reconstruction (LWFR)
nodal updates and local/periodic mass conservation on Gauss–Legendre and Gauss–Lobatto–Legendre
quadrature rules, inflow Dirichlet boundary quadrature error estimates, and the Vincent
one-parameter correction polynomial verification for Radau and $g_2$.

## Main declarations

* `Papers.«arxiv-2207.02954».rkfrRhs`,
  `Papers.«arxiv-2207.02954».rkfrRhs_eq_frDiffMatrix`,
  `Papers.«arxiv-2207.02954».sum_weights_rkfrRhs`: semi-discrete RKFR nodal right-hand
  side, FR differentiation-matrix form, and weighted-sum conservation identity.
* `Papers.«arxiv-2207.02954».taylorTimeAvg`,
  `Papers.«arxiv-2207.02954».taylorTruncPoly`,
  `Papers.«arxiv-2207.02954».intervalIntegral_taylorTruncPoly_div`,
  `Papers.«arxiv-2207.02954».norm_sub_smul_taylorTimeAvg_le`: Banach-space time-averaged
  Taylor flux, integral average identity, and Taylor remainder bound.
* `Papers.«arxiv-2207.02954».cauchyKowalevski_iteratedDeriv`,
  `Papers.«arxiv-2207.02954».norm_sub_smul_taylorTimeAvg_pde_le`: smooth
  Cauchy–Kowalevski PDE derivative commutation $\partial_t^{m+1} u = -\partial_x (\partial_t^m f)$
  and resulting Lax–Wendroff Taylor approximation bound.
* `Papers.«arxiv-2207.02954».lwfrUpdate`,
  `Papers.«arxiv-2207.02954».lwfrUpdate_eq_frDiffMatrix`,
  `Papers.«arxiv-2207.02954».lwfrUpdate_conservative`,
  `Papers.«arxiv-2207.02954».lwfrUpdate_integral_conservative`,
  `Papers.«arxiv-2207.02954».lwfrUpdate_periodic_totalMass_eq`: single-step LWFR nodal
  update, cell-level quadrature and physical-integral conservation (specialized to Gauss–Legendre
  with Radau and Gauss–Lobatto–Legendre with $g_2$), and periodic multi-cell telescoping total
  mass conservation.
* `Papers.«arxiv-2207.02954».dirichletBoundaryFlux`,
  `Papers.«arxiv-2207.02954».abs_dirichletBoundaryFlux_sub_integral_le`,
  `Papers.«arxiv-2207.02954».abs_dirichletBoundaryFlux_sub_integral_le_order_succ`:
  inflow Dirichlet boundary numerical flux via $(N + 1)$-point Gauss–Legendre quadrature and
  $O(\Delta t^{2N+2})$ / $O(\Delta t^{N+1})$ error bounds.
* `Papers.«arxiv-2207.02954».leadingCoeff_legendre`,
  `Papers.«arxiv-2207.02954».vincentLeftPoly`,
  `Papers.«arxiv-2207.02954».vincentRightPoly`,
  `Papers.«arxiv-2207.02954».g2VincentParam`,
  `Papers.«arxiv-2207.02954».vincentLeftPoly_zero`,
  `Papers.«arxiv-2207.02954».vincentLeftPoly_g2VincentParam`: Vincent one-parameter
  correction family recovering Radau at $c = 0$ and $g_2$ at
  $c = \frac{2(N + 1)}{(2N + 1) N (a_N N!)^2}$.
* `Papers.«arxiv-2207.02954».gl_one_radau_conservation_witness`,
  `Papers.«arxiv-2207.02954».gll_two_g2_conservation_witness`,
  `Papers.«arxiv-2207.02954».taylorTimeAvg_pde_witness`: concrete non-vacuity witnesses
  on 2-point Gauss–Legendre (`N = 1`), 3-point Gauss–Lobatto–Legendre (`N = 2`), and smooth linear
  advection.

## Source correspondence

* `paper.tex`:
  - `\label{sec:rk}`: `rkfrRhs`, `rkfrRhs_eq_frDiffMatrix`, `sum_weights_rkfrRhs`.
  - Lines 233–241 (Vincent parameter check): `leadingCoeff_legendre`, `vincentEta`,
    `vincentLeftPoly`, `vincentRightPoly`, `g2VincentParam`, `vincentLeftPoly_zero`,
    `vincentRightPoly_zero`, `vincentLeftPoly_g2VincentParam`, `vincentRightPoly_g2VincentParam`.
  - `\label{eq:tavgflux}`, `\label{eq:tvgproperty}`, `\label{eq:lwtay}`: `taylorTimeAvg`,
    `taylorTruncPoly`, `intervalIntegral_taylorTruncPoly_div`, `norm_sub_smul_taylorTimeAvg_le`,
    `cauchyKowalevski_iteratedDeriv`.
  - `\label{eq:uplwfr}`, `\label{eq:upmean}`, `\label{sec:reconstruction}`: `lwfrUpdate`,
    `lwfrUpdate_eq_frDiffMatrix`, `lwfrUpdate_conservative`, `lwfrUpdate_integral_conservative`,
    `lwfrUpdate_conservative_gl_radau`, `lwfrUpdate_conservative_gll_g2`,
    `lwfrUpdate_periodic_totalMass_eq`.
  - Lines 696–702 (inflow Dirichlet boundary quadrature): `dirichletBoundaryFlux`,
    `abs_dirichletBoundaryFlux_sub_integral_le`,
    `abs_dirichletBoundaryFlux_sub_integral_le_order_succ`.
-/

@[expose] public section

open scoped Polynomial Matrix ContDiff

namespace Papers.arxiv_2207_02954

/-! ### 1. Semi-Discrete RKFR Scheme and Conservation -/

section RKFR

private lemma poly_continuous (p : ℝ[X]) : Continuous fun x : ℝ ↦ p.eval x :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

/-- Exact quadrature identity for the derivative of `continuousFluxPoly`: when `Q` is exact of
degree `N`, `Q.nodes` are pairwise distinct, `(gL, gR)` is a correction pair of degrees at most
`N + 1`, the weighted sum of `(continuousFluxPoly ...).derivative` at the nodes equals `fR - fL`. -/
theorem sum_weights_mul_continuousFluxPoly_deriv {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1)
    (fL fR : ℝ) (F : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), Q.weights j *
        (continuousFluxPoly Q.nodes gL gR fL fR F).derivative.eval (Q.nodes j) =
      fR - fL := by
  let Fh : ℝ[X] := continuousFluxPoly Q.nodes gL gR fL fR F
  have hdeg : Fh.derivative.natDegree ≤ N := by
    have hFh : Fh.natDegree ≤ N + 1 := natDegree_continuousFluxPoly_le hξ hgL hgR fL fR F
    exact (Polynomial.natDegree_derivative_le Fh).trans (by omega)
  have hquad : Q.eval (fun ξ ↦ Fh.derivative.eval ξ) =
      ∫ ξ in (0 : ℝ)..1, Fh.derivative.eval ξ := hQ Fh.derivative hdeg
  have hftc : ∫ ξ in (0 : ℝ)..1, Fh.derivative.eval ξ = Fh.eval 1 - Fh.eval 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ Fh.hasDerivAt t)
      ((poly_continuous Fh.derivative).intervalIntegrable _ _)
  rw [Quadrature.UnitRule.eval_apply] at hquad
  simp_rw [smul_eq_mul] at hquad
  rw [hquad, hftc, continuousFluxPoly_eval_one Q.nodes hg fL fR F,
    continuousFluxPoly_eval_zero Q.nodes hg fL fR F]

/-- Semi-discrete Runge–Kutta flux reconstruction (RKFR) right-hand side at solution nodes `ξ`:
`-(xR - xL)⁻¹ * ∂_ξ f_h(ξ_j)`. -/
noncomputable def rkfrRhs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (xL xR fL fR : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun j ↦ -(xR - xL)⁻¹ *
    (continuousFluxPoly ξ gL gR fL fR (fun k ↦ f (u k))).derivative.eval (ξ j)

theorem rkfrRhs_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (xL xR fL fR : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    rkfrRhs ξ gL gR xL xR fL fR f u = fun j ↦ -(xR - xL)⁻¹ *
      (continuousFluxPoly ξ gL gR fL fR (fun k ↦ f (u k))).derivative.eval (ξ j) := rfl

@[grind =]
theorem rkfrRhs_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (xL xR fL fR : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    rkfrRhs ξ gL gR xL xR fL fR f u j = -(xR - xL)⁻¹ *
      (continuousFluxPoly ξ gL gR fL fR (fun k ↦ f (u k))).derivative.eval (ξ j) := rfl

/-- Differentiation-matrix representation of `rkfrRhs` in terms of `frDiffMatrix` and
`corrDerivVec`. -/
theorem rkfrRhs_eq_frDiffMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (xL xR fL fR : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    rkfrRhs ξ gL gR xL xR fL fR f u j = -(xR - xL)⁻¹ *
      (fL • corrDerivVec ξ gL + frDiffMatrix ξ gL gR *ᵥ (fun k ↦ f (u k)) +
        fR • corrDerivVec ξ gR) j := by
  rw [rkfrRhs_apply, continuousFluxPoly_deriv_eq_frDiffMatrix]

/-- **Semi-discrete RKFR conservation identity**: for an `(N + 1)`-point quadrature rule `Q` exact
of degree `N` with pairwise distinct nodes and a degree-`(N + 1)` correction pair `(gL, gR)` on a
nondegenerate cell (`xR - xL ≠ 0`),
`(xR - xL) * ∑ j, Q.weights j * rkfrRhs ... j = -(fR - fL)`. -/
theorem sum_weights_rkfrRhs {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1)
    {xL xR : ℝ} (hdx : xR - xL ≠ 0) (fL fR : ℝ) (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    (xR - xL) * ∑ j : Fin (N + 1), Q.weights j * rkfrRhs Q.nodes gL gR xL xR fL fR f u j =
      -(fR - fL) := by
  have hsum : (∑ j : Fin (N + 1), Q.weights j * rkfrRhs Q.nodes gL gR xL xR fL fR f u j) =
      -(xR - xL)⁻¹ * ∑ j : Fin (N + 1), Q.weights j *
        (continuousFluxPoly Q.nodes gL gR fL fR (fun k ↦ f (u k))).derivative.eval
          (Q.nodes j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rkfrRhs_apply]
    ring
  rw [hsum, sum_weights_mul_continuousFluxPoly_deriv hQ hξ hg hgL hgR fL fR (fun k ↦ f (u k))]
  rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hdx, neg_one_mul]

/-- Semi-discrete RKFR conservation specialized to `(N + 1)`-point Gauss–Legendre nodes and the
Radau correction pair (all `N : ℕ`). -/
theorem sum_weights_rkfrRhs_gl_radau {N : ℕ} {xL xR : ℝ} (hdx : xR - xL ≠ 0) (fL fR : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    (xR - xL) * ∑ j : Fin (N + 1), (Quadrature.gaussLegendreUnitRule N).weights j *
        rkfrRhs (Quadrature.gaussLegendreUnitRule N).nodes
          (radauLeftPoly N) (radauRightPoly N) xL xR fL fR f u j =
      -(fR - fL) :=
  sum_weights_rkfrRhs ((Quadrature.isExactOfDegree_gaussLegendreUnitRule N).mono (by omega))
    (by simpa using Quadrature.injective_gaussLegendreUnitNodes N)
    (isCorrectionPair_radau N) (natDegree_radauLeftPoly N).le (natDegree_radauRightPoly N).le
    hdx fL fR f u

/-- Semi-discrete RKFR conservation specialized to `(N + 1)`-point Gauss–Lobatto–Legendre nodes and
the $g_2$ correction pair (`1 ≤ N`). -/
theorem sum_weights_rkfrRhs_gll_g2 {N : ℕ} (hN : 1 ≤ N) {xL xR : ℝ} (hdx : xR - xL ≠ 0)
    (fL fR : ℝ) (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) :
    (xR - xL) * ∑ j : Fin (N + 1), (Quadrature.gaussLobattoUnitRule N).weights j *
        rkfrRhs (Quadrature.gaussLobattoUnitRule N).nodes
          (g2LeftPoly N) (g2RightPoly N) xL xR fL fR f u j =
      -(fR - fL) :=
  sum_weights_rkfrRhs ((Quadrature.isExactOfDegree_gaussLobattoUnitRule hN).mono (by omega))
    (by simpa using Quadrature.injective_gaussLobattoUnitNodes N)
    (isCorrectionPair_g2 hN) (natDegree_g2LeftPoly hN).le (natDegree_g2RightPoly hN).le
    hdx fL fR f u

end RKFR

/-! ### 2. Time-Averaged Taylor Flux and Cauchy–Kowalevski Commutation -/

section TaylorTimeAvg

section Algebraic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Time-averaged Taylor flux of order `N` over step `dt` from temporal Taylor coefficients
`c : ℕ → E` (representing $\partial_t^m f$):
$\sum_{m=0}^N \frac{\Delta t^m}{(m+1)!} c_m$. -/
noncomputable def taylorTimeAvg (N : ℕ) (dt : ℝ) (c : ℕ → E) : E :=
  ∑ m ∈ Finset.range (N + 1), (dt ^ m / ((m + 1).factorial : ℝ)) • c m

theorem taylorTimeAvg_def (N : ℕ) (dt : ℝ) (c : ℕ → E) :
    taylorTimeAvg N dt c =
      ∑ m ∈ Finset.range (N + 1), (dt ^ m / ((m + 1).factorial : ℝ)) • c m := rfl

@[grind =]
theorem taylorTimeAvg_apply (N : ℕ) (dt : ℝ) (c : ℕ → E) :
    taylorTimeAvg N dt c =
      ∑ m ∈ Finset.range (N + 1), (dt ^ m / ((m + 1).factorial : ℝ)) • c m := rfl

@[simp]
theorem taylorTimeAvg_zero (dt : ℝ) (c : ℕ → E) : taylorTimeAvg 0 dt c = c 0 := by
  simp [taylorTimeAvg_apply]

@[simp]
theorem taylorTimeAvg_zero_dt (N : ℕ) (c : ℕ → E) : taylorTimeAvg N 0 c = c 0 := by
  rw [taylorTimeAvg_apply, Finset.sum_range_succ']
  simp

@[simp]
theorem taylorTimeAvg_zero_coeff (N : ℕ) (dt : ℝ) :
    taylorTimeAvg N dt (fun _ ↦ (0 : E)) = 0 := by
  simp [taylorTimeAvg_apply]

theorem taylorTimeAvg_succ (N : ℕ) (dt : ℝ) (c : ℕ → E) :
    taylorTimeAvg (N + 1) dt c =
      taylorTimeAvg N dt c + (dt ^ (N + 1) / ((N + 2).factorial : ℝ)) • c (N + 1) := by
  rw [taylorTimeAvg_apply, Finset.sum_range_succ, ← taylorTimeAvg_apply]

/-- Degree-`N` truncated Taylor polynomial around `t0` with derivative coefficients `c : ℕ → E`:
$\sum_{m=0}^N \frac{(t - t_0)^m}{m!} c_m$. -/
noncomputable def taylorTruncPoly (N : ℕ) (t0 : ℝ) (c : ℕ → E) (t : ℝ) : E :=
  ∑ m ∈ Finset.range (N + 1), ((t - t0) ^ m / (m.factorial : ℝ)) • c m

theorem taylorTruncPoly_def (N : ℕ) (t0 : ℝ) (c : ℕ → E) :
    taylorTruncPoly N t0 c =
      fun t ↦ ∑ m ∈ Finset.range (N + 1), ((t - t0) ^ m / (m.factorial : ℝ)) • c m := rfl

@[grind =]
theorem taylorTruncPoly_apply (N : ℕ) (t0 : ℝ) (c : ℕ → E) (t : ℝ) :
    taylorTruncPoly N t0 c t =
      ∑ m ∈ Finset.range (N + 1), ((t - t0) ^ m / (m.factorial : ℝ)) • c m := rfl

@[simp]
theorem taylorTruncPoly_zero (t0 : ℝ) (c : ℕ → E) (t : ℝ) :
    taylorTruncPoly 0 t0 c t = c 0 := by
  simp [taylorTruncPoly_apply]

@[simp]
theorem taylorTruncPoly_self (N : ℕ) (t0 : ℝ) (c : ℕ → E) :
    taylorTruncPoly N t0 c t0 = c 0 := by
  rw [taylorTruncPoly_apply, Finset.sum_range_succ']
  simp

end Algebraic

section IntegralAndRemainder

private lemma intervalIntegral_sub_pow (t0 dt : ℝ) (m : ℕ) :
    ∫ t in t0..(t0 + dt), (t - t0) ^ m = dt ^ (m + 1) / ((m : ℝ) + 1) := by
  have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc t0 (t0 + dt),
      HasDerivAt (fun s : ℝ ↦ (s - t0) ^ (m + 1) / ((m : ℝ) + 1)) ((t - t0) ^ m) t := by
    intro t _
    have hpow : HasDerivAt (fun s : ℝ ↦ (s - t0) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (t - t0) ^ m * 1) t :=
      ((hasDerivAt_id t).sub_const t0).pow (m + 1)
    refine (hpow.div_const ((m : ℝ) + 1)).congr_deriv ?_
    push_cast
    field_simp [hm_ne]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ (t - t0) ^ m).intervalIntegrable _ _)
  simpa using hint

/-- Integral of `taylorTruncPoly` over `[t0, t0 + dt]` equals `dt • taylorTimeAvg N dt c`. -/
theorem intervalIntegral_taylorTruncPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (N : ℕ) (t0 dt : ℝ) (c : ℕ → E) :
    ∫ t in t0..(t0 + dt), taylorTruncPoly N t0 c t = dt • taylorTimeAvg N dt c := by
  simp_rw [taylorTruncPoly_apply]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦
    (by fun_prop : Continuous fun t : ℝ ↦
      ((t - t0) ^ m / (m.factorial : ℝ)) • c m).intervalIntegrable _ _]
  rw [taylorTimeAvg_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [intervalIntegral.integral_smul_const, smul_smul]
  congr 1
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral_sub_pow, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
  have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hmfac]

/-- **Time-averaged Taylor integral identity**: for `dt ≠ 0`,
`dt⁻¹ • ∫ t in t0..(t0 + dt), taylorTruncPoly N t0 c t = taylorTimeAvg N dt c`. -/
theorem intervalIntegral_taylorTruncPoly_div {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (N : ℕ) (t0 : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (c : ℕ → E) :
    dt⁻¹ • ∫ t in t0..(t0 + dt), taylorTruncPoly N t0 c t = taylorTimeAvg N dt c := by
  rw [intervalIntegral_taylorTruncPoly, inv_smul_smul₀ hdt]

/-- **Lax–Wendroff Taylor remainder bound**: if `u : ℝ → E` is `C^{N+2}` on `[t0, t0 + dt]`
(`0 ≤ dt`) with `‖u^{(N+2)}‖ ≤ B` and its time derivatives at `t0` satisfy the Cauchy–Kowalevski
substitution `u^{(m+1)}(t0) = -fluxXDeriv m` for `m ≤ N`, then
`‖u (t0 + dt) - (u t0 - dt • taylorTimeAvg N dt fluxXDeriv)‖ ≤ B * dt ^ (N + 2) / (N + 1)!`. -/
theorem norm_sub_smul_taylorTimeAvg_le {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t0 dt B : ℝ} (hdt : 0 ≤ dt) {u : ℝ → E}
    (hu : ContDiffOn ℝ (N + 2) u (Set.Icc t0 (t0 + dt)))
    (hB : ∀ s ∈ Set.Icc t0 (t0 + dt),
      ‖iteratedDerivWithin (N + 2) u (Set.Icc t0 (t0 + dt)) s‖ ≤ B)
    {fluxXDeriv : ℕ → E}
    (hck : ∀ m ≤ N, iteratedDerivWithin (m + 1) u (Set.Icc t0 (t0 + dt)) t0 = -fluxXDeriv m) :
    ‖u (t0 + dt) - (u t0 - dt • taylorTimeAvg N dt fluxXDeriv)‖ ≤
      B * dt ^ (N + 2) / ((N + 1).factorial : ℝ) := by
  have hab : t0 ≤ t0 + dt := by linarith
  have hx : t0 + dt ∈ Set.Icc t0 (t0 + dt) := Set.right_mem_Icc.mpr hab
  have hu' : ContDiffOn ℝ (↑(N + 1) + 1) u (Set.Icc t0 (t0 + dt)) := by
    simpa [add_assoc, one_add_one_eq_two] using hu
  have hrem := taylor_mean_remainder_bound (n := N + 1) hu' hx hB
  have htaylor : taylorWithinEval u (N + 1) (Set.Icc t0 (t0 + dt)) t0 (t0 + dt) =
      u t0 - dt • taylorTimeAvg N dt fluxXDeriv := by
    rw [taylor_within_apply, Finset.sum_range_succ']
    simp only [add_sub_cancel_left, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      mul_one, iteratedDerivWithin_zero, one_smul]
    have htail :
        (∑ m ∈ Finset.range (N + 1),
          (((m + 1).factorial : ℝ)⁻¹ * dt ^ (m + 1)) •
            iteratedDerivWithin (m + 1) u (Set.Icc t0 (t0 + dt)) t0) =
          -(dt • taylorTimeAvg N dt fluxXDeriv) := by
      rw [taylorTimeAvg_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hck m hm_le, smul_neg, smul_smul]
      congr 1
      rw [show dt * (dt ^ m / ((m + 1).factorial : ℝ)) =
          ((m + 1).factorial : ℝ)⁻¹ * dt ^ (m + 1) by rw [pow_succ']; ring]
    rw [htail, neg_add_eq_sub]
  rw [htaylor, add_sub_cancel_left] at hrem
  rw [show N + 1 + 1 = N + 2 by omega] at hrem
  exact hrem

end IntegralAndRemainder

section CauchyKowalevski

private lemma contDiff_uncurry_deriv_time {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
    ContDiff ℝ ∞ (Function.uncurry fun s t ↦ deriv (g s) t) := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (g p.1) p.2) (Set.univ ×ˢ Set.univ) :=
    ContDiffOn.fderiv_right isOpen_univ (by simpa using hg.contDiffOn)
  rw [Set.univ_prod_univ, contDiffOn_univ] at h1
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ fderiv ℝ (g p.1) p.2 1) := h1.clm_apply contDiff_const
  change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv (g p.1) p.2)
  simpa [fderiv_apply_one_eq_deriv] using h2

private lemma contDiff_uncurry_iteratedDeriv_time {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (m : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry fun s t ↦ iteratedDeriv m (g s) t) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ m ih =>
    simpa [Function.uncurry, iteratedDeriv_succ] using contDiff_uncurry_deriv_time ih

private lemma deriv_comm_of_contDiff {g : ℝ → ℝ → ℝ} (hg : ContDiff ℝ 2 (Function.uncurry g))
    (x t : ℝ) :
    deriv (fun τ ↦ deriv (fun s ↦ g s τ) x) t =
      deriv (fun s ↦ deriv (fun τ ↦ g s τ) t) x := by
  let G : ℝ × ℝ → ℝ := Function.uncurry g
  have hG_diff : Differentiable ℝ G := hg.differentiable (by norm_num)
  have hG_fderiv_diff : Differentiable ℝ (fderiv ℝ G) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hdx : ∀ a b : ℝ, deriv (fun s ↦ g s b) a = fderiv ℝ G (a, b) (1, 0) := fun a b ↦ by
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, b)) (1, 0) a :=
      (hasDerivAt_id a).prodMk (hasDerivAt_const a b)
    exact ((hG_diff (a, b)).hasFDerivAt.comp_hasDerivAt a hcurve).deriv
  have hdt : ∀ a b : ℝ, deriv (fun τ ↦ g a τ) b = fderiv ℝ G (a, b) (0, 1) := fun a b ↦ by
    have hcurve : HasDerivAt (fun τ : ℝ ↦ (a, τ)) (0, 1) b :=
      (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
    exact ((hG_diff (a, b)).hasFDerivAt.comp_hasDerivAt b hcurve).deriv
  have h1 : deriv (fun τ ↦ deriv (fun s ↦ g s τ) x) t =
      fderiv ℝ (fderiv ℝ G) (x, t) (0, 1) (1, 0) := by
    simp_rw [hdx]
    have happ : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ G p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ G) (x, t)))
        (x, t) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (x, t)
        (hG_fderiv_diff (x, t)).hasFDerivAt
    have hcurve : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact (happ.comp_hasDerivAt t hcurve).deriv
  have h2 : deriv (fun s ↦ deriv (fun τ ↦ g s τ) t) x =
      fderiv ℝ (fderiv ℝ G) (x, t) (1, 0) (0, 1) := by
    simp_rw [hdt]
    have happ : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ G p (0, 1))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ G) (x, t)))
        (x, t) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp (x, t)
        (hG_fderiv_diff (x, t)).hasFDerivAt
    have hcurve : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact (happ.comp_hasDerivAt x hcurve).deriv
  have hsymm : IsSymmSndFDerivAt ℝ G (x, t) := hg.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [h1, h2, hsymm.eq (0, 1) (1, 0)]

/-- **Smooth Cauchy–Kowalevski PDE derivative commutation**: if `f : ℝ → ℝ → ℝ` is $C^\infty$
jointly in `(x, t)` and `u, f` satisfy $\partial_t u(x, t) = -\partial_x f(x, t)$ everywhere, then
for every `m : ℕ`, $\partial_t^{m+1} u(x, t) = -\partial_x(\partial_t^m f)(x, t)$. -/
theorem cauchyKowalevski_iteratedDeriv {u f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hpde : ∀ x t : ℝ, deriv (u x) t = -deriv (fun s ↦ f s t) x) :
    ∀ m : ℕ, ∀ x t : ℝ,
      iteratedDeriv (m + 1) (u x) t = -deriv (fun s ↦ iteratedDeriv m (f s) t) x := by
  intro m
  induction m with
  | zero =>
    intro x t
    simpa [iteratedDeriv_one, iteratedDeriv_zero] using hpde x t
  | succ m ih =>
    intro x t
    have hg : ContDiff ℝ 2 (Function.uncurry fun s τ ↦ iteratedDeriv m (f s) τ) :=
      (contDiff_uncurry_iteratedDeriv_time hf m).of_le (by simp)
    have h1 : iteratedDeriv (m + 2) (u x) t =
        -deriv (fun τ ↦ deriv (fun s ↦ iteratedDeriv m (f s) τ) x) t := by
      rw [iteratedDeriv_succ]
      have hfun : iteratedDeriv (m + 1) (u x) =
          -(fun τ ↦ deriv (fun s ↦ iteratedDeriv m (f s) τ) x) :=
        funext fun τ ↦ ih x τ
      rw [hfun, deriv.neg]
    have h2 : deriv (fun s ↦ iteratedDeriv (m + 1) (f s) t) x =
        deriv (fun s ↦ deriv (fun τ ↦ iteratedDeriv m (f s) τ) t) x := by
      simp_rw [iteratedDeriv_succ]
    rw [h1, h2, deriv_comm_of_contDiff hg x t]

/-- Analytic specialization (`ContDiff ℝ ⊤`) of `cauchyKowalevski_iteratedDeriv`. -/
theorem cauchyKowalevski_iteratedDeriv_analytic {u f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ ⊤ (Function.uncurry f))
    (hpde : ∀ x t : ℝ, deriv (u x) t = -deriv (fun s ↦ f s t) x) :
    ∀ m : ℕ, ∀ x t : ℝ,
      iteratedDeriv (m + 1) (u x) t = -deriv (fun s ↦ iteratedDeriv m (f s) t) x :=
  cauchyKowalevski_iteratedDeriv (hf.of_le le_top) hpde

/-- **Lax–Wendroff Taylor error bound for smooth PDE solutions**: combining
`cauchyKowalevski_iteratedDeriv` and `norm_sub_smul_taylorTimeAvg_le` on `[t0, t0 + dt]` (`0 < dt`),
a smooth solution of `u_t = -f_x` satisfies the $O(\Delta t^{N+2})$ single-step Taylor estimate
with spatial derivatives of time-differentiated fluxes. -/
theorem norm_sub_smul_taylorTimeAvg_pde_le {N : ℕ} {u f : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hpde : ∀ x t : ℝ, deriv (u x) t = -deriv (fun s ↦ f s t) x)
    {x t0 dt B : ℝ} (hdt : 0 < dt)
    (hB : ∀ s ∈ Set.Icc t0 (t0 + dt),
      ‖iteratedDerivWithin (N + 2) (u x) (Set.Icc t0 (t0 + dt)) s‖ ≤ B) :
    ‖u x (t0 + dt) -
        (u x t0 - dt • taylorTimeAvg N dt (fun m ↦ deriv (fun s ↦ iteratedDeriv m (f s) t0) x))‖ ≤
      B * dt ^ (N + 2) / ((N + 1).factorial : ℝ) := by
  have hu_x : ContDiff ℝ ∞ (u x) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hu_on : ContDiffOn ℝ (N + 2) (u x) (Set.Icc t0 (t0 + dt)) :=
    (hu_x.of_le (by simp)).contDiffOn
  have hab : t0 < t0 + dt := by linarith
  have hud : UniqueDiffOn ℝ (Set.Icc t0 (t0 + dt)) := uniqueDiffOn_Icc hab
  have hmem : t0 ∈ Set.Icc t0 (t0 + dt) := Set.left_mem_Icc.mpr hab.le
  have hck : ∀ m ≤ N,
      iteratedDerivWithin (m + 1) (u x) (Set.Icc t0 (t0 + dt)) t0 =
        -deriv (fun s ↦ iteratedDeriv m (f s) t0) x := by
    intro m _
    have hcd_at : ContDiffAt ℝ (m + 1) (u x) t0 := (hu_x.of_le (by simp)).contDiffAt
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hud hcd_at hmem, ← iteratedDeriv_eq_iteratedFDeriv]
    exact cauchyKowalevski_iteratedDeriv hf hpde m x t0
  exact norm_sub_smul_taylorTimeAvg_le hdt.le hu_on hB hck

end CauchyKowalevski

end TaylorTimeAvg

/-! ### 3. 1D LWFR Collocation Update and Conservation -/

section LWFRConservation

/-- Single-step Lax–Wendroff flux reconstruction (LWFR) nodal update on cell `[xL, xR]`:
`(u_j)^{n+1} = u_j - (dt / (xR - xL)) * ∂_ξ F_h(ξ_j)`. -/
noncomputable def lwfrUpdate {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (xL xR dt fL fR : ℝ) (F u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  fun j ↦ u j - (dt / (xR - xL)) *
    (continuousFluxPoly ξ gL gR fL fR F).derivative.eval (ξ j)

theorem lwfrUpdate_def {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (xL xR dt fL fR : ℝ)
    (F u : Fin (N + 1) → ℝ) :
    lwfrUpdate ξ gL gR xL xR dt fL fR F u =
      fun j ↦ u j - (dt / (xR - xL)) *
        (continuousFluxPoly ξ gL gR fL fR F).derivative.eval (ξ j) := rfl

@[grind =]
theorem lwfrUpdate_apply {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (xL xR dt fL fR : ℝ)
    (F u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    lwfrUpdate ξ gL gR xL xR dt fL fR F u j =
      u j - (dt / (xR - xL)) *
        (continuousFluxPoly ξ gL gR fL fR F).derivative.eval (ξ j) := rfl

/-- Differentiation-matrix representation of `lwfrUpdate` in terms of `frDiffMatrix` and
`corrDerivVec`. -/
theorem lwfrUpdate_eq_frDiffMatrix {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X])
    (xL xR dt fL fR : ℝ) (F u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    lwfrUpdate ξ gL gR xL xR dt fL fR F u j =
      u j - (dt / (xR - xL)) *
        (fL • corrDerivVec ξ gL + frDiffMatrix ξ gL gR *ᵥ F + fR • corrDerivVec ξ gR) j := by
  rw [lwfrUpdate_apply, continuousFluxPoly_deriv_eq_frDiffMatrix]

/-- Forward-Euler equivalence between `lwfrUpdate` evaluated on instantaneous nodal fluxes
`k ↦ f (u k)` and `rkfrRhs`. -/
theorem lwfrUpdate_eq_rkfrRhs {N : ℕ} (ξ : Fin (N + 1) → ℝ) (gL gR : ℝ[X]) (xL xR dt fL fR : ℝ)
    (f : ℝ → ℝ) (u : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    lwfrUpdate ξ gL gR xL xR dt fL fR (fun k ↦ f (u k)) u j =
      u j + dt * rkfrRhs ξ gL gR xL xR fL fR f u j := by
  rw [lwfrUpdate_apply, rkfrRhs_apply, div_eq_mul_inv]
  ring

/-- Physical integral of a degree-`N` nodal reconstruction on `[xL, xR]` equals `(xR - xL)` times
quadrature evaluation on the reference unit interval `[0, 1]` when `Q.IsExactOfDegree N`,
`Function.Injective Q.nodes`, and `xR - xL ≠ 0`. -/
theorem integral_nodalReconstruct_refCoord {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {xL xR : ℝ} (hdx : xR - xL ≠ 0)
    (v : Fin (N + 1) → ℝ) :
    ∫ x in xL..xR, Lagrange.nodalReconstruct Q.nodes v (refCoord xL xR x) =
      (xR - xL) * Q.eval (fun ξ ↦ Lagrange.nodalReconstruct Q.nodes v ξ) := by
  rw [Quadrature.integral_affine_pullback_eq xL xR
    (fun x ↦ Lagrange.nodalReconstruct Q.nodes v (refCoord xL xR x))]
  have hpull : ∀ ξ : ℝ,
      Lagrange.nodalReconstruct Q.nodes v (refCoord xL xR (xL + ξ * (xR - xL))) =
        Lagrange.nodalReconstruct Q.nodes v ξ := fun ξ ↦ by
    rw [show xL + ξ * (xR - xL) = elemMap xL xR ξ by rw [elemMap_apply]; ring,
      refCoord_elemMap hdx]
  simp_rw [hpull, ← discontFluxPoly_eval]
  rw [hQ (discontFluxPoly Q.nodes v) (natDegree_discontFluxPoly_le hξ v)]

/-- **Single-cell LWFR quadrature conservation**: for an `(N + 1)`-point quadrature rule `Q` exact
of degree `N` with pairwise distinct nodes and a degree-`(N + 1)` correction pair `(gL, gR)` on
`[xL, xR]` (`xR - xL ≠ 0`),
`(xR - xL) * Q.eval (nodalReconstruct (lwfrUpdate ...))` equals
`(xR - xL) * Q.eval (nodalReconstruct u) - dt * (fR - fL)`. -/
theorem lwfrUpdate_conservative {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1)
    {xL xR : ℝ} (hdx : xR - xL ≠ 0) (dt fL fR : ℝ) (F u : Fin (N + 1) → ℝ) :
    (xR - xL) * Q.eval (fun ξ ↦
        Lagrange.nodalReconstruct Q.nodes (lwfrUpdate Q.nodes gL gR xL xR dt fL fR F u) ξ) =
      (xR - xL) * Q.eval (fun ξ ↦ Lagrange.nodalReconstruct Q.nodes u ξ) - dt * (fR - fL) := by
  have heval_v : ∀ v : Fin (N + 1) → ℝ,
      Q.eval (fun ξ ↦ Lagrange.nodalReconstruct Q.nodes v ξ) =
        ∑ j : Fin (N + 1), Q.weights j * v j := fun v ↦ by
    rw [Quadrature.UnitRule.eval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Lagrange.nodalReconstruct_node hξ v j, smul_eq_mul]
  rw [heval_v, heval_v]
  have hsum : (∑ j : Fin (N + 1), Q.weights j * lwfrUpdate Q.nodes gL gR xL xR dt fL fR F u j) =
      (∑ j : Fin (N + 1), Q.weights j * u j) -
        (dt / (xR - xL)) * ∑ j : Fin (N + 1), Q.weights j *
          (continuousFluxPoly Q.nodes gL gR fL fR F).derivative.eval (Q.nodes j) := by
    simp_rw [lwfrUpdate_apply, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, sum_weights_mul_continuousFluxPoly_deriv hQ hξ hg hgL hgR fL fR F, mul_sub,
    ← mul_assoc, mul_div_cancel₀ dt hdx]

/-- **Single-cell LWFR physical integral conservation**:
$\int_{x_L}^{x_R} u_h^{n+1}(x)\,\mathrm{d}x =
  \int_{x_L}^{x_R} u_h^n(x)\,\mathrm{d}x - \Delta t (F_R - F_L)$. -/
theorem lwfrUpdate_integral_conservative {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree N) (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]}
    (hg : IsCorrectionPair gL gR) (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1)
    {xL xR : ℝ} (hdx : xR - xL ≠ 0) (dt fL fR : ℝ) (F u : Fin (N + 1) → ℝ) :
    ∫ x in xL..xR,
        Lagrange.nodalReconstruct Q.nodes (lwfrUpdate Q.nodes gL gR xL xR dt fL fR F u)
          (refCoord xL xR x) =
      (∫ x in xL..xR, Lagrange.nodalReconstruct Q.nodes u (refCoord xL xR x)) -
        dt * (fR - fL) := by
  rw [integral_nodalReconstruct_refCoord hQ hξ hdx, integral_nodalReconstruct_refCoord hQ hξ hdx,
    lwfrUpdate_conservative hQ hξ hg hgL hgR hdx]

/-- Specialization of `lwfrUpdate_conservative` to `(N + 1)`-point Gauss–Legendre quadrature and
the Radau correction pair (all `N : ℕ`). -/
theorem lwfrUpdate_conservative_gl_radau {N : ℕ} {xL xR : ℝ} (hdx : xR - xL ≠ 0)
    (dt fL fR : ℝ) (F u : Fin (N + 1) → ℝ) :
    (xR - xL) * (Quadrature.gaussLegendreUnitRule N).eval (fun ξ ↦
        Lagrange.nodalReconstruct (Quadrature.gaussLegendreUnitRule N).nodes
          (lwfrUpdate (Quadrature.gaussLegendreUnitRule N).nodes
            (radauLeftPoly N) (radauRightPoly N) xL xR dt fL fR F u) ξ) =
      (xR - xL) * (Quadrature.gaussLegendreUnitRule N).eval (fun ξ ↦
        Lagrange.nodalReconstruct (Quadrature.gaussLegendreUnitRule N).nodes u ξ) -
        dt * (fR - fL) :=
  lwfrUpdate_conservative ((Quadrature.isExactOfDegree_gaussLegendreUnitRule N).mono (by omega))
    (by simpa using Quadrature.injective_gaussLegendreUnitNodes N)
    (isCorrectionPair_radau N) (natDegree_radauLeftPoly N).le (natDegree_radauRightPoly N).le
    hdx dt fL fR F u

/-- Physical-integral conservation specialized to `(N + 1)`-point Gauss–Legendre quadrature and
the Radau correction pair (all `N : ℕ`). -/
theorem lwfrUpdate_integral_conservative_gl_radau {N : ℕ} {xL xR : ℝ} (hdx : xR - xL ≠ 0)
    (dt fL fR : ℝ) (F u : Fin (N + 1) → ℝ) :
    ∫ x in xL..xR,
        Lagrange.nodalReconstruct (Quadrature.gaussLegendreUnitRule N).nodes
          (lwfrUpdate (Quadrature.gaussLegendreUnitRule N).nodes
            (radauLeftPoly N) (radauRightPoly N) xL xR dt fL fR F u)
          (refCoord xL xR x) =
      (∫ x in xL..xR,
        Lagrange.nodalReconstruct (Quadrature.gaussLegendreUnitRule N).nodes u
          (refCoord xL xR x)) -
        dt * (fR - fL) :=
  lwfrUpdate_integral_conservative
    ((Quadrature.isExactOfDegree_gaussLegendreUnitRule N).mono (by omega))
    (by simpa using Quadrature.injective_gaussLegendreUnitNodes N)
    (isCorrectionPair_radau N) (natDegree_radauLeftPoly N).le (natDegree_radauRightPoly N).le
    hdx dt fL fR F u

/-- Specialization of `lwfrUpdate_conservative` to `(N + 1)`-point Gauss–Lobatto–Legendre
quadrature and the $g_2$ correction pair (`1 ≤ N`). -/
theorem lwfrUpdate_conservative_gll_g2 {N : ℕ} (hN : 1 ≤ N) {xL xR : ℝ} (hdx : xR - xL ≠ 0)
    (dt fL fR : ℝ) (F u : Fin (N + 1) → ℝ) :
    (xR - xL) * (Quadrature.gaussLobattoUnitRule N).eval (fun ξ ↦
        Lagrange.nodalReconstruct (Quadrature.gaussLobattoUnitRule N).nodes
          (lwfrUpdate (Quadrature.gaussLobattoUnitRule N).nodes
            (g2LeftPoly N) (g2RightPoly N) xL xR dt fL fR F u) ξ) =
      (xR - xL) * (Quadrature.gaussLobattoUnitRule N).eval (fun ξ ↦
        Lagrange.nodalReconstruct (Quadrature.gaussLobattoUnitRule N).nodes u ξ) -
        dt * (fR - fL) :=
  lwfrUpdate_conservative ((Quadrature.isExactOfDegree_gaussLobattoUnitRule hN).mono (by omega))
    (by simpa using Quadrature.injective_gaussLobattoUnitNodes N)
    (isCorrectionPair_g2 hN) (natDegree_g2LeftPoly hN).le (natDegree_g2RightPoly hN).le
    hdx dt fL fR F u

/-- Physical-integral conservation specialized to `(N + 1)`-point Gauss–Lobatto–Legendre
quadrature and the $g_2$ correction pair (`1 ≤ N`). -/
theorem lwfrUpdate_integral_conservative_gll_g2 {N : ℕ} (hN : 1 ≤ N) {xL xR : ℝ} (hdx : xR - xL ≠ 0)
    (dt fL fR : ℝ) (F u : Fin (N + 1) → ℝ) :
    ∫ x in xL..xR,
        Lagrange.nodalReconstruct (Quadrature.gaussLobattoUnitRule N).nodes
          (lwfrUpdate (Quadrature.gaussLobattoUnitRule N).nodes
            (g2LeftPoly N) (g2RightPoly N) xL xR dt fL fR F u)
          (refCoord xL xR x) =
      (∫ x in xL..xR,
        Lagrange.nodalReconstruct (Quadrature.gaussLobattoUnitRule N).nodes u
          (refCoord xL xR x)) -
        dt * (fR - fL) :=
  lwfrUpdate_integral_conservative
    ((Quadrature.isExactOfDegree_gaussLobattoUnitRule hN).mono (by omega))
    (by simpa using Quadrature.injective_gaussLobattoUnitNodes N)
    (isCorrectionPair_g2 hN) (natDegree_g2LeftPoly hN).le (natDegree_g2RightPoly hN).le
    hdx dt fL fR F u

private lemma sum_periodic_flux_diff {M : ℕ} [NeZero M] (fFace : Fin M → ℝ) :
    ∑ e : Fin M, (fFace (e + 1) - fFace e) = 0 := by
  have hshift : ∑ e : Fin M, fFace (e + 1) = ∑ e : Fin M, fFace e :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin M)) _ _ fun _ ↦ rfl
  rw [Finset.sum_sub_distrib, hshift, sub_self]

/-- **Multi-cell periodic quadrature mass conservation**: across `M` periodic cells (`NeZero M`)
sharing unique interface fluxes `fFace e` at the left face of cell `e` and `fFace (e + 1)` at the
right face of cell `e`, the total quadrature mass is invariant under `lwfrUpdate`. -/
theorem lwfrUpdate_periodic_quadMass_eq {N M : ℕ} [NeZero M]
    {Q : Quadrature.UnitRule (N + 1)} (hQ : Q.IsExactOfDegree N)
    (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]} (hg : IsCorrectionPair gL gR)
    (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1) {xL xR : Fin M → ℝ}
    (hdx : ∀ e : Fin M, xR e - xL e ≠ 0) (dt : ℝ) (fFace : Fin M → ℝ)
    (F u : Fin M → Fin (N + 1) → ℝ) :
    ∑ e : Fin M, (xR e - xL e) * Q.eval (fun ξ ↦
        Lagrange.nodalReconstruct Q.nodes
          (lwfrUpdate Q.nodes gL gR (xL e) (xR e) dt (fFace e) (fFace (e + 1)) (F e) (u e)) ξ) =
      ∑ e : Fin M, (xR e - xL e) * Q.eval (fun ξ ↦ Lagrange.nodalReconstruct Q.nodes (u e) ξ) := by
  have hcell : ∀ e : Fin M,
      (xR e - xL e) * Q.eval (fun ξ ↦
        Lagrange.nodalReconstruct Q.nodes
          (lwfrUpdate Q.nodes gL gR (xL e) (xR e) dt (fFace e) (fFace (e + 1)) (F e) (u e)) ξ) =
      (xR e - xL e) * Q.eval (fun ξ ↦ Lagrange.nodalReconstruct Q.nodes (u e) ξ) -
        dt * (fFace (e + 1) - fFace e) := fun e ↦
    lwfrUpdate_conservative hQ hξ hg hgL hgR (hdx e) dt (fFace e) (fFace (e + 1)) (F e) (u e)
  simp_rw [hcell, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_periodic_flux_diff, mul_zero,
    sub_zero]

/-- **Multi-cell periodic physical total mass conservation**: across `M` periodic cells (`NeZero M`)
sharing unique interface fluxes `fFace e` and `fFace (e + 1)`, the total physical integral mass
`∑ e, ∫ x in xL e..xR e, u_h(x)` is exactly conserved by `lwfrUpdate`. -/
theorem lwfrUpdate_periodic_totalMass_eq {N M : ℕ} [NeZero M]
    {Q : Quadrature.UnitRule (N + 1)} (hQ : Q.IsExactOfDegree N)
    (hξ : Function.Injective Q.nodes) {gL gR : ℝ[X]} (hg : IsCorrectionPair gL gR)
    (hgL : gL.natDegree ≤ N + 1) (hgR : gR.natDegree ≤ N + 1) {xL xR : Fin M → ℝ}
    (hdx : ∀ e : Fin M, xR e - xL e ≠ 0) (dt : ℝ) (fFace : Fin M → ℝ)
    (F u : Fin M → Fin (N + 1) → ℝ) :
    ∑ e : Fin M, ∫ x in xL e..xR e,
        Lagrange.nodalReconstruct Q.nodes
          (lwfrUpdate Q.nodes gL gR (xL e) (xR e) dt (fFace e) (fFace (e + 1)) (F e) (u e))
          (refCoord (xL e) (xR e) x) =
      ∑ e : Fin M, ∫ x in xL e..xR e,
        Lagrange.nodalReconstruct Q.nodes (u e) (refCoord (xL e) (xR e) x) := by
  simp_rw [integral_nodalReconstruct_refCoord hQ hξ (hdx _)]
  exact lwfrUpdate_periodic_quadMass_eq hQ hξ hg hgL hgR hdx dt fFace F u

end LWFRConservation

/-! ### 4. Inflow Dirichlet Boundary Quadrature -/

section DirichletBoundary

/-- Time-averaged inflow Dirichlet boundary numerical flux approximated by `(N + 1)`-point
Gauss–Legendre quadrature over `[tn, tn + dt]`:
`dt⁻¹ * Q_GL.evalInterval tn dt (fun t ↦ f (g t))`. -/
noncomputable def dirichletBoundaryFlux (N : ℕ) (f g : ℝ → ℝ) (tn dt : ℝ) : ℝ :=
  dt⁻¹ * (Quadrature.gaussLegendreUnitRule N).evalInterval tn dt (fun t ↦ f (g t))

theorem dirichletBoundaryFlux_def (N : ℕ) (f g : ℝ → ℝ) (tn dt : ℝ) :
    dirichletBoundaryFlux N f g tn dt =
      dt⁻¹ * (Quadrature.gaussLegendreUnitRule N).evalInterval tn dt (fun t ↦ f (g t)) := rfl

@[grind =]
theorem dirichletBoundaryFlux_apply (N : ℕ) (f g : ℝ → ℝ) (tn dt : ℝ) :
    dirichletBoundaryFlux N f g tn dt =
      dt⁻¹ * (Quadrature.gaussLegendreUnitRule N).evalInterval tn dt (fun t ↦ f (g t)) := rfl

/-- When `dt ≠ 0`, `dirichletBoundaryFlux` reduces to direct reference-interval Gauss–Legendre
evaluation `(gaussLegendreUnitRule N).eval (fun τ ↦ f (g (tn + dt * τ)))`. -/
theorem dirichletBoundaryFlux_eq_eval (N : ℕ) (f g : ℝ → ℝ) (tn : ℝ) {dt : ℝ} (hdt : dt ≠ 0) :
    dirichletBoundaryFlux N f g tn dt =
      (Quadrature.gaussLegendreUnitRule N).eval (fun τ ↦ f (g (tn + dt * τ))) := by
  rw [dirichletBoundaryFlux_apply, Quadrature.UnitRule.evalInterval_eq_smul_eval, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hdt, one_mul]

/-- General quadrature-order error bound for `dirichletBoundaryFlux` at any exactness degree
`d ≤ 2 * N + 1`. -/
theorem abs_dirichletBoundaryFlux_sub_integral_le_of_le {N d : ℕ} (hd : d ≤ 2 * N + 1)
    (f g : ℝ → ℝ) {tn dt B : ℝ} (hdt : 0 < dt)
    (hfg : ContDiffOn ℝ (d + 1) (fun t ↦ f (g t)) (Set.Icc tn (tn + dt)))
    (hB : ∀ s ∈ Set.Icc tn (tn + dt),
      ‖iteratedDerivWithin (d + 1) (fun t ↦ f (g t)) (Set.Icc tn (tn + dt)) s‖ ≤ B) :
    |dt⁻¹ * (∫ t in tn..(tn + dt), f (g t)) - dirichletBoundaryFlux N f g tn dt| ≤
      2 * B / ((d + 1).factorial : ℝ) * dt ^ (d + 1) := by
  have hQ_mem : (Quadrature.gaussLegendreUnitRule N).IsInUnitInterval :=
    Quadrature.isInUnitInterval_gaussLegendreUnitRule N
  have hQ_deg : (Quadrature.gaussLegendreUnitRule N).IsExactOfDegree d :=
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule N).mono hd
  have hbound := Quadrature.UnitRule.norm_integral_sub_evalInterval_le_of_contDiff
    hQ_mem hQ_deg hdt hfg hB
  rw [Quadrature.weightNorm_gaussLegendreUnitRule N, Real.norm_eq_abs] at hbound
  have hdiff : |dt⁻¹ * (∫ t in tn..(tn + dt), f (g t)) - dirichletBoundaryFlux N f g tn dt| =
      dt⁻¹ * |(∫ t in tn..(tn + dt), f (g t)) -
        (Quadrature.gaussLegendreUnitRule N).evalInterval tn dt (fun t ↦ f (g t))| := by
    rw [dirichletBoundaryFlux_apply, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hdt)]
  rw [hdiff]
  calc dt⁻¹ * |(∫ t in tn..(tn + dt), f (g t)) -
          (Quadrature.gaussLegendreUnitRule N).evalInterval tn dt (fun t ↦ f (g t))|
      ≤ dt⁻¹ * ((1 + 1) * B / ((d + 1).factorial : ℝ) * dt ^ (d + 2)) :=
        mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hdt).le
    _ = 2 * B / ((d + 1).factorial : ℝ) * dt ^ (d + 1) := by
        rw [show d + 2 = (d + 1) + 1 by omega, pow_succ']
        field_simp [hdt.ne']
        ring

/-- **Sharp Gauss–Legendre inflow Dirichlet boundary error bound**: for `t ↦ f (g t)` of class
`C^{2N+2}` on `[tn, tn + dt]` (`0 < dt`), the `(N + 1)`-point Gauss–Legendre boundary flux error
is at most `2 * B / (2N + 2)! * dt ^ (2N + 2)`. -/
theorem abs_dirichletBoundaryFlux_sub_integral_le {N : ℕ} (f g : ℝ → ℝ) {tn dt B : ℝ}
    (hdt : 0 < dt)
    (hfg : ContDiffOn ℝ (2 * N + 2) (fun t ↦ f (g t)) (Set.Icc tn (tn + dt)))
    (hB : ∀ s ∈ Set.Icc tn (tn + dt),
      ‖iteratedDerivWithin (2 * N + 2) (fun t ↦ f (g t)) (Set.Icc tn (tn + dt)) s‖ ≤ B) :
    |dt⁻¹ * (∫ t in tn..(tn + dt), f (g t)) - dirichletBoundaryFlux N f g tn dt| ≤
      2 * B / ((2 * N + 2).factorial : ℝ) * dt ^ (2 * N + 2) :=
  abs_dirichletBoundaryFlux_sub_integral_le_of_le (d := 2 * N + 1) le_rfl f g hdt hfg hB

/-- **Order-`(N + 1)` inflow Dirichlet boundary error bound**: even under minimal `C^{N+1}`
regularity on `[tn, tn + dt]` (`0 < dt`), `(N + 1)`-point Gauss–Legendre quadrature meets the
required $O(\Delta t^{N+1})$ accuracy matching the Lax–Wendroff temporal truncation error. -/
theorem abs_dirichletBoundaryFlux_sub_integral_le_order_succ {N : ℕ} (f g : ℝ → ℝ) {tn dt B : ℝ}
    (hdt : 0 < dt)
    (hfg : ContDiffOn ℝ (N + 1) (fun t ↦ f (g t)) (Set.Icc tn (tn + dt)))
    (hB : ∀ s ∈ Set.Icc tn (tn + dt),
      ‖iteratedDerivWithin (N + 1) (fun t ↦ f (g t)) (Set.Icc tn (tn + dt)) s‖ ≤ B) :
    |dt⁻¹ * (∫ t in tn..(tn + dt), f (g t)) - dirichletBoundaryFlux N f g tn dt| ≤
      2 * B / ((N + 1).factorial : ℝ) * dt ^ (N + 1) :=
  abs_dirichletBoundaryFlux_sub_integral_le_of_le (d := N) (by omega) f g hdt hfg hB

end DirichletBoundary

/-! ### 5. Vincent Correction Parameter Family (Radau and `g₂`) -/

section VincentFamily

/-- Closed-form leading coefficient $a_n = \frac{(2n)!}{2^n (n!)^2}$ of the classical Legendre
polynomial `Polynomial.legendre n`. -/
theorem leadingCoeff_legendre (n : ℕ) :
    (Polynomial.legendre n).leadingCoeff =
      ((2 * n).factorial : ℝ) / (2 ^ n * (n.factorial : ℝ) ^ 2) := by
  let p : ℝ[X] := (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ)
  let q : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)
  have hleg : Polynomial.legendre n = p.comp q := Polynomial.legendre_def n
  have hp_deg : p.natDegree = n := by
    rw [show p = (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ) from rfl,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (algebraMap ℤ ℝ)),
      Polynomial.natDegree_shiftedLegendre]
  have hp_lead : p.leadingCoeff = (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) := by
    rw [Polynomial.leadingCoeff, hp_deg,
      show p = (Polynomial.shiftedLegendre n).map (algebraMap ℤ ℝ) from rfl,
      Polynomial.coeff_map, Polynomial.coeff_shiftedLegendre]
    simp [two_mul]
  have hq_eq : q = Polynomial.C (-1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ) := by
    apply Polynomial.funext
    intro t
    simp [q]
    ring
  have hq_deg : q.natDegree = 1 := by
    rw [hq_eq, Polynomial.natDegree_linear (by norm_num)]
  have hq_lead : q.leadingCoeff = -1 / 2 := by
    rw [Polynomial.leadingCoeff, hq_deg, hq_eq, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_succ]
    simp
  have hcomp_lead : (p.comp q).leadingCoeff = p.leadingCoeff * q.leadingCoeff ^ p.natDegree :=
    Polynomial.leadingCoeff_comp (by rw [hq_deg]; exact one_ne_zero)
  have hchoose : ((2 * n).choose n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
    have hnat : (2 * n).choose n * n.factorial * (2 * n - n).factorial = (2 * n).factorial :=
      Nat.choose_mul_factorial_mul_factorial (n := 2 * n) (k := n) (by omega)
    rw [show 2 * n - n = n by omega, mul_assoc, ← sq] at hnat
    exact_mod_cast hnat
  have hfac_ne : (n.factorial : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [hleg, hcomp_lead, hp_lead, hq_lead, hp_deg]
  have hpow : (-1 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n = (2 ^ n : ℝ)⁻¹ := by
    rw [← mul_pow, show (-1 : ℝ) * (-1 / 2) = 2⁻¹ by norm_num, inv_pow]
  calc (-1 : ℝ) ^ n * ((2 * n).choose n : ℝ) * (-1 / 2 : ℝ) ^ n
      = ((2 * n).choose n : ℝ) * ((-1 : ℝ) ^ n * (-1 / 2 : ℝ) ^ n) := by ring
    _ = (((2 * n).factorial : ℝ) / (n.factorial : ℝ) ^ 2) * (2 ^ n : ℝ)⁻¹ := by
        rw [hpow, ← hchoose, mul_div_cancel_right₀ _ hfac_ne]
    _ = ((2 * n).factorial : ℝ) / (2 ^ n * (n.factorial : ℝ) ^ 2) := by ring

/-- Strict positivity of the leading coefficient of `Polynomial.legendre n`. -/
theorem leadingCoeff_legendre_pos (n : ℕ) : 0 < (Polynomial.legendre n).leadingCoeff := by
  rw [leadingCoeff_legendre]
  positivity

/-- Auxiliary Vincent stabilization ratio $\eta_N(c) = \frac{c (2N + 1) (a_N N!)^2}{2}$ where
$a_N = (\mathrm{legendre}\, N).\mathrm{leadingCoeff}$. -/
noncomputable def vincentEta (N : ℕ) (c : ℝ) : ℝ :=
  c * (2 * (N : ℝ) + 1) * ((Polynomial.legendre N).leadingCoeff * (N.factorial : ℝ)) ^ 2 / 2

theorem vincentEta_def (N : ℕ) (c : ℝ) :
    vincentEta N c =
      c * (2 * (N : ℝ) + 1) * ((Polynomial.legendre N).leadingCoeff * (N.factorial : ℝ)) ^ 2 / 2 :=
  rfl

@[grind =]
theorem vincentEta_apply (N : ℕ) (c : ℝ) :
    vincentEta N c =
      c * (2 * (N : ℝ) + 1) * ((Polynomial.legendre N).leadingCoeff * (N.factorial : ℝ)) ^ 2 / 2 :=
  rfl

@[simp]
theorem vincentEta_zero (N : ℕ) : vincentEta N 0 = 0 := by
  simp [vincentEta_apply]

/-- Left Vincent one-parameter correction polynomial of degree `N + 1` on `[0, 1]`. -/
noncomputable def vincentLeftPoly (N : ℕ) (c : ℝ) : ℝ[X] :=
  Polynomial.C ((-1 : ℝ) ^ N / 2) *
    ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) -
      Polynomial.C ((1 + vincentEta N c)⁻¹) *
        (Polynomial.C (vincentEta N c) *
            (Polynomial.legendre (N - 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
          (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)))

/-- Right Vincent one-parameter correction polynomial of degree `N + 1` on `[0, 1]`. -/
noncomputable def vincentRightPoly (N : ℕ) (c : ℝ) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) *
    ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
      Polynomial.C ((1 + vincentEta N c)⁻¹) *
        (Polynomial.C (vincentEta N c) *
            (Polynomial.legendre (N - 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
          (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)))

theorem vincentLeftPoly_def (N : ℕ) (c : ℝ) :
    vincentLeftPoly N c =
      Polynomial.C ((-1 : ℝ) ^ N / 2) *
        ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) -
          Polynomial.C ((1 + vincentEta N c)⁻¹) *
            (Polynomial.C (vincentEta N c) *
                (Polynomial.legendre (N - 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
              (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1))) :=
  rfl

theorem vincentRightPoly_def (N : ℕ) (c : ℝ) :
    vincentRightPoly N c =
      Polynomial.C (1 / 2 : ℝ) *
        ((Polynomial.legendre N).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
          Polynomial.C ((1 + vincentEta N c)⁻¹) *
            (Polynomial.C (vincentEta N c) *
                (Polynomial.legendre (N - 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1) +
              (Polynomial.legendre (N + 1)).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1))) :=
  rfl

@[grind =]
theorem vincentLeftPoly_eval (N : ℕ) (c ξ : ℝ) :
    (vincentLeftPoly N c).eval ξ =
      ((-1 : ℝ) ^ N / 2) *
        ((Polynomial.legendre N).eval (2 * ξ - 1) -
          (vincentEta N c * (Polynomial.legendre (N - 1)).eval (2 * ξ - 1) +
            (Polynomial.legendre (N + 1)).eval (2 * ξ - 1)) / (1 + vincentEta N c)) := by
  simp only [vincentLeftPoly_def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
  ring

@[grind =]
theorem vincentRightPoly_eval (N : ℕ) (c ξ : ℝ) :
    (vincentRightPoly N c).eval ξ =
      (1 / 2 : ℝ) *
        ((Polynomial.legendre N).eval (2 * ξ - 1) +
          (vincentEta N c * (Polynomial.legendre (N - 1)).eval (2 * ξ - 1) +
            (Polynomial.legendre (N + 1)).eval (2 * ξ - 1)) / (1 + vincentEta N c)) := by
  simp only [vincentRightPoly_def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
  ring

/-- The Vincent parameter $c = \frac{2(N + 1)}{(2N + 1) N (a_N N!)^2}$ corresponding to the $g_2$
correction function of degree `N + 1`. -/
noncomputable def g2VincentParam (N : ℕ) : ℝ :=
  2 * ((N : ℝ) + 1) /
    ((2 * (N : ℝ) + 1) * (N : ℝ) * ((Polynomial.legendre N).leadingCoeff * (N.factorial : ℝ)) ^ 2)

theorem g2VincentParam_def (N : ℕ) :
    g2VincentParam N =
      2 * ((N : ℝ) + 1) /
        ((2 * (N : ℝ) + 1) * (N : ℝ) *
          ((Polynomial.legendre N).leadingCoeff * (N.factorial : ℝ)) ^ 2) := rfl

theorem g2VincentParam_pos {N : ℕ} (hN : 1 ≤ N) : 0 < g2VincentParam N := by
  rw [g2VincentParam_def]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha_pos : 0 < (Polynomial.legendre N).leadingCoeff := leadingCoeff_legendre_pos N
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  positivity

theorem vincentEta_g2VincentParam {N : ℕ} (hN : 1 ≤ N) :
    vincentEta N (g2VincentParam N) = ((N : ℝ) + 1) / (N : ℝ) := by
  rw [vincentEta_apply, g2VincentParam_def]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2N_ne : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
  have ha_ne : (Polynomial.legendre N).leadingCoeff ≠ 0 := (leadingCoeff_legendre_pos N).ne'
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hsq_ne : ((Polynomial.legendre N).leadingCoeff * (N.factorial : ℝ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero ha_ne hfac_ne)
  field_simp [hN_ne, h2N_ne, hsq_ne]

/-- At `c = 0`, `vincentLeftPoly N 0` coincides with `radauLeftPoly N`. -/
@[simp]
theorem vincentLeftPoly_zero (N : ℕ) : vincentLeftPoly N 0 = radauLeftPoly N := by
  rw [vincentLeftPoly_def, radauLeftPoly_def, vincentEta_zero]
  simp

/-- At `c = 0`, `vincentRightPoly N 0` coincides with `radauRightPoly N`. -/
@[simp]
theorem vincentRightPoly_zero (N : ℕ) : vincentRightPoly N 0 = radauRightPoly N := by
  rw [vincentRightPoly_def, radauRightPoly_def, vincentEta_zero]
  simp

/-- At `c = g2VincentParam N` (`1 ≤ N`), `vincentLeftPoly` coincides with `g2LeftPoly N`. -/
theorem vincentLeftPoly_g2VincentParam {N : ℕ} (hN : 1 ≤ N) :
    vincentLeftPoly N (g2VincentParam N) = g2LeftPoly N := by
  apply Polynomial.funext
  intro ξ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2N_ne : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
  rw [vincentLeftPoly_eval, g2LeftPoly_eval, vincentEta_g2VincentParam hN]
  field_simp [hN_ne, h2N_ne]
  ring

/-- At `c = g2VincentParam N` (`1 ≤ N`), `vincentRightPoly` coincides with `g2RightPoly N`. -/
theorem vincentRightPoly_g2VincentParam {N : ℕ} (hN : 1 ≤ N) :
    vincentRightPoly N (g2VincentParam N) = g2RightPoly N := by
  apply Polynomial.funext
  intro ξ
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2N_ne : 2 * (N : ℝ) + 1 ≠ 0 := by positivity
  rw [vincentRightPoly_eval, g2RightPoly_eval, vincentEta_g2VincentParam hN]
  field_simp [hN_ne, h2N_ne]
  ring

/-- For `1 ≤ N` and any parameter `c` with `1 + vincentEta N c ≠ 0`, `(vincentLeftPoly N c,
vincentRightPoly N c)` satisfies the correction-pair endpoint conditions. -/
theorem isCorrectionPair_vincent {N : ℕ} (hN : 1 ≤ N) {c : ℝ} (hc : 1 + vincentEta N c ≠ 0) :
    IsCorrectionPair (vincentLeftPoly N c) (vincentRightPoly N c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [isCorrectionPair_iff]
  have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  have hm1 : (-1 : ℝ) ^ (m + 1 - 1) = -(-1 : ℝ) ^ (m + 1) := by
    rw [show m + 1 - 1 = m by omega, pow_succ, mul_neg_one, neg_neg]
  have hm2 : (-1 : ℝ) ^ (m + 1 + 1) = -(-1 : ℝ) ^ (m + 1) := by
    rw [pow_succ, mul_neg_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vincentLeftPoly_eval, mul_zero, zero_sub, Polynomial.legendre_eval_neg_one,
      Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one, hm1, hm2]
    have hnum : vincentEta (m + 1) c * -(-1 : ℝ) ^ (m + 1) + -(-1 : ℝ) ^ (m + 1) =
        -(1 + vincentEta (m + 1) c) * (-1 : ℝ) ^ (m + 1) := by ring
    rw [hnum, neg_mul, neg_div, mul_div_cancel_left₀ _ hc, sub_neg_eq_add]
    calc (-1 : ℝ) ^ (m + 1) / 2 * ((-1 : ℝ) ^ (m + 1) + (-1 : ℝ) ^ (m + 1))
        = (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1) := by ring
      _ = 1 := hpow
  · rw [vincentLeftPoly_eval, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
      Polynomial.legendre_eval_one, Polynomial.legendre_eval_one, Polynomial.legendre_eval_one]
    field_simp [hc]
    ring
  · rw [vincentRightPoly_eval, mul_zero, zero_sub, Polynomial.legendre_eval_neg_one,
      Polynomial.legendre_eval_neg_one, Polynomial.legendre_eval_neg_one, hm1, hm2]
    field_simp [hc]
    ring
  · rw [vincentRightPoly_eval, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
      Polynomial.legendre_eval_one, Polynomial.legendre_eval_one, Polynomial.legendre_eval_one]
    field_simp [hc]
    ring

private lemma natDegree_legendre_comp_two_sub_one_le {N k : ℕ} (hk : k ≤ N + 1) :
    ((Polynomial.legendre k).comp (Polynomial.C (2 : ℝ) * Polynomial.X - 1)).natDegree ≤ N + 1 := by
  have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact Polynomial.natDegree_comp_le.trans (by
    rw [Polynomial.natDegree_legendre]
    exact (Nat.mul_le_mul_left k hlin).trans (by simpa using hk))

/-- Degree bound `(vincentLeftPoly N c).natDegree ≤ N + 1` for every `N : ℕ` and `c : ℝ`. -/
theorem natDegree_vincentLeftPoly_le (N : ℕ) (c : ℝ) : (vincentLeftPoly N c).natDegree ≤ N + 1 := by
  rw [vincentLeftPoly_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_legendre_comp_two_sub_one_le (Nat.le_succ N)) ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
        (natDegree_legendre_comp_two_sub_one_le (by omega)))
      (natDegree_legendre_comp_two_sub_one_le le_rfl))

/-- Degree bound `(vincentRightPoly N c).natDegree ≤ N + 1` for every `N : ℕ` and `c : ℝ`. -/
theorem natDegree_vincentRightPoly_le (N : ℕ) (c : ℝ) :
    (vincentRightPoly N c).natDegree ≤ N + 1 := by
  rw [vincentRightPoly_def]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_add_le _ _).trans
    (max_le (natDegree_legendre_comp_two_sub_one_le (Nat.le_succ N)) ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
        (natDegree_legendre_comp_two_sub_one_le (by omega)))
      (natDegree_legendre_comp_two_sub_one_le le_rfl))

end VincentFamily

/-! ### 6. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness on 2-point Gauss–Legendre nodes (`N = 1`) with Radau correction:
verifies semi-discrete RKFR conservation, LWFR quadrature and physical-integral conservation on
`[0, 2]` with `dt = 1 / 4`, exact evaluation of `dirichletBoundaryFlux 1` for `f(u) = u^2`,
nonzero degree-`4` quadrature error `7 / 36 ≠ 1 / 5` on `f(u) = u^4`, and the `N = 1` Vincent
`g₂` parameter `4 / 3`. -/
theorem gl_one_radau_conservation_witness (fL fR : ℝ) (F u : Fin 2 → ℝ) (f : ℝ → ℝ) :
    let Q := Quadrature.gaussLegendreUnitRule 1
    let gL := radauLeftPoly 1
    let gR := radauRightPoly 1
    (2 : ℝ) * ∑ j : Fin 2, Q.weights j * rkfrRhs Q.nodes gL gR 0 2 fL fR f u j = -(fR - fL) ∧
      (2 : ℝ) * Q.eval (fun ξ ↦
        Lagrange.nodalReconstruct Q.nodes (lwfrUpdate Q.nodes gL gR 0 2 (1 / 4) fL fR F u) ξ) =
        (2 : ℝ) * Q.eval (fun ξ ↦ Lagrange.nodalReconstruct Q.nodes u ξ) - (1 / 4) * (fR - fL) ∧
      (∫ x in (0 : ℝ)..2,
        Lagrange.nodalReconstruct Q.nodes (lwfrUpdate Q.nodes gL gR 0 2 (1 / 4) fL fR F u)
          (refCoord 0 2 x)) =
        (∫ x in (0 : ℝ)..2, Lagrange.nodalReconstruct Q.nodes u (refCoord 0 2 x)) -
          (1 / 4) * (fR - fL) ∧
      dirichletBoundaryFlux 1 (fun s ↦ s ^ 2) id 0 1 = 1 / 3 ∧
      dirichletBoundaryFlux 1 (fun s ↦ s ^ 4) id 0 1 = 7 / 36 ∧
      g2VincentParam 1 = 4 / 3 := by
  have hdx : (2 : ℝ) - 0 ≠ 0 := by norm_num
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using sum_weights_rkfrRhs_gl_radau (N := 1) hdx fL fR f u
  · simpa using lwfrUpdate_conservative_gl_radau (N := 1) hdx (1 / 4) fL fR F u
  · simpa using lwfrUpdate_integral_conservative_gl_radau (N := 1) hdx (1 / 4) fL fR F u
  · rw [dirichletBoundaryFlux_eq_eval 1 (fun s ↦ s ^ 2) id 0 one_ne_zero,
      Quadrature.UnitRule.eval_apply, Fin.sum_univ_two]
    simp only [id_eq, zero_add, one_mul, Quadrature.gaussLegendreUnitRule_nodes,
      Quadrature.gaussLegendreUnitNodes_one_zero, Quadrature.gaussLegendreUnitNodes_one_one,
      Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Quadrature.gaussLegendreUnitRule_one_weights_one, smul_eq_mul]
    field_simp [hpos.ne']
    nlinarith [hsq]
  · rw [dirichletBoundaryFlux_eq_eval 1 (fun s ↦ s ^ 4) id 0 one_ne_zero,
      Quadrature.UnitRule.eval_apply, Fin.sum_univ_two]
    simp only [id_eq, zero_add, one_mul, Quadrature.gaussLegendreUnitRule_nodes,
      Quadrature.gaussLegendreUnitNodes_one_zero, Quadrature.gaussLegendreUnitNodes_one_one,
      Quadrature.gaussLegendreUnitRule_one_weights_zero,
      Quadrature.gaussLegendreUnitRule_one_weights_one, smul_eq_mul]
    have h4 : Real.sqrt 3 ^ 4 = 9 := by calc
      Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq]; norm_num
    field_simp [hpos.ne']
    nlinarith [hsq, h4]
  · rw [g2VincentParam_def, leadingCoeff_legendre]
    norm_num

/-- Non-vacuity witness on 3-point Gauss–Lobatto–Legendre nodes (`N = 2`) with $g_2$ correction:
verifies LWFR cell conservation on `[0, 3]` with `dt = 1 / 2`, 2-cell periodic telescoping
conservation, the `N = 2` Vincent $g_2$ parameter `1 / 15`, and exact recovery of
`g2LeftPoly 2` and `g2RightPoly 2`. -/
theorem gll_two_g2_conservation_witness (fL fR : ℝ) (F u : Fin 3 → ℝ)
    (fFace : Fin 2 → ℝ) (FMesh uMesh : Fin 2 → Fin 3 → ℝ) :
    let Q := Quadrature.gaussLobattoUnitRule 2
    let gL := g2LeftPoly 2
    let gR := g2RightPoly 2
    let xL : Fin 2 → ℝ := ![(0 : ℝ), 1]
    let xR : Fin 2 → ℝ := ![(1 : ℝ), 3]
    (3 : ℝ) * Q.eval (fun ξ ↦
        Lagrange.nodalReconstruct Q.nodes (lwfrUpdate Q.nodes gL gR 0 3 (1 / 2) fL fR F u) ξ) =
        (3 : ℝ) * Q.eval (fun ξ ↦ Lagrange.nodalReconstruct Q.nodes u ξ) - (1 / 2) * (fR - fL) ∧
      (∫ x in (0 : ℝ)..3,
        Lagrange.nodalReconstruct Q.nodes (lwfrUpdate Q.nodes gL gR 0 3 (1 / 2) fL fR F u)
          (refCoord 0 3 x)) =
        (∫ x in (0 : ℝ)..3, Lagrange.nodalReconstruct Q.nodes u (refCoord 0 3 x)) -
          (1 / 2) * (fR - fL) ∧
      (∑ e : Fin 2, ∫ x in xL e..xR e,
        Lagrange.nodalReconstruct Q.nodes
          (lwfrUpdate Q.nodes gL gR (xL e) (xR e) (1 / 2) (fFace e) (fFace (e + 1))
            (FMesh e) (uMesh e))
          (refCoord (xL e) (xR e) x)) =
        (∑ e : Fin 2, ∫ x in xL e..xR e,
          Lagrange.nodalReconstruct Q.nodes (uMesh e) (refCoord (xL e) (xR e) x)) ∧
      g2VincentParam 2 = 1 / 15 ∧
      vincentLeftPoly 2 (1 / 15) = g2LeftPoly 2 ∧
      vincentRightPoly 2 (1 / 15) = g2RightPoly 2 := by
  have hdx : (3 : ℝ) - 0 ≠ 0 := by norm_num
  have hdx_mesh : ∀ e : Fin 2, ![(1 : ℝ), 3] e - ![(0 : ℝ), 1] e ≠ 0 := by
    intro e
    fin_cases e <;> norm_num
  have hv2 : g2VincentParam 2 = 1 / 15 := by
    rw [g2VincentParam_def, leadingCoeff_legendre]
    norm_num
  refine ⟨?_, ?_, ?_, hv2, ?_, ?_⟩
  · simpa using lwfrUpdate_conservative_gll_g2 (N := 2) (by omega) hdx (1 / 2) fL fR F u
  · simpa using lwfrUpdate_integral_conservative_gll_g2 (N := 2) (by omega) hdx (1 / 2) fL fR F u
  · exact lwfrUpdate_periodic_totalMass_eq
      ((Quadrature.isExactOfDegree_gaussLobattoUnitRule (by omega)).mono (by omega))
      (by simpa using Quadrature.injective_gaussLobattoUnitNodes 2)
      (isCorrectionPair_g2 (by omega)) (natDegree_g2LeftPoly (by omega)).le
      (natDegree_g2RightPoly (by omega)).le hdx_mesh (1 / 2) fFace FMesh uMesh
  · rw [← hv2]
    exact vincentLeftPoly_g2VincentParam (by omega)
  · rw [← hv2]
    exact vincentRightPoly_g2VincentParam (by omega)

/-- Concrete Cauchy–Kowalevski PDE and Taylor time-average witness on the linear advection solution
`u x t = (x - t) ^ 2`, `f x t = (x - t) ^ 2` solving `∂_t u = -∂_x f`: verifies the PDE
commutation `iteratedDeriv (m + 1) (u x) t = -deriv (fun s ↦ iteratedDeriv m (f s) t) x`, the
exact time-average integral identity, and exact zero 2nd-order (`N = 1`) Lax–Wendroff Taylor
remainder. -/
theorem taylorTimeAvg_pde_witness (x t0 dt : ℝ) :
    let u : ℝ → ℝ → ℝ := fun s τ ↦ (s - τ) ^ 2
    (∀ m : ℕ, ∀ s τ : ℝ,
      iteratedDeriv (m + 1) (u s) τ = -deriv (fun r ↦ iteratedDeriv m (u r) τ) s) ∧
    (dt ≠ 0 →
      dt⁻¹ • ∫ τ in t0..(t0 + dt),
        taylorTruncPoly 1 t0 (fun m ↦ iteratedDeriv m (u x) t0) τ =
        taylorTimeAvg 1 dt (fun m ↦ iteratedDeriv m (u x) t0)) ∧
    (0 < dt →
      u x (t0 + dt) =
        u x t0 - dt • taylorTimeAvg 1 dt (fun m ↦ deriv (fun s ↦ iteratedDeriv m (u s) t0) x)) := by
  let u : ℝ → ℝ → ℝ := fun s τ ↦ (s - τ) ^ 2
  have hu_smooth : ContDiff ℝ ∞ (Function.uncurry u) := by
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
    exact (contDiff_fst.sub contDiff_snd).pow 2
  have hpde : ∀ s τ : ℝ, deriv (u s) τ = -deriv (fun r ↦ u r τ) s := fun s τ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (s - t) ^ 2) (-2 * (s - τ)) τ := by
      have ht := ((hasDerivAt_const τ s).sub (hasDerivAt_id τ)).pow 2
      refine ht.congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]
      ring
    have h2 : HasDerivAt (fun r : ℝ ↦ (r - τ) ^ 2) (2 * (s - τ)) s := by
      have hr := ((hasDerivAt_id s).sub_const τ).pow 2
      refine hr.congr_deriv ?_
      simp only [id_eq]
      ring
    rw [h1.deriv, h2.deriv]
    ring
  have hck := cauchyKowalevski_iteratedDeriv hu_smooth hpde
  refine ⟨hck, fun hdt ↦ intervalIntegral_taylorTruncPoly_div 1 t0 hdt _, fun hdt ↦ ?_⟩
  have hB : ∀ s ∈ Set.Icc t0 (t0 + dt),
      ‖iteratedDerivWithin 3 (u x) (Set.Icc t0 (t0 + dt)) s‖ ≤ 0 := by
    intro s hs
    have hux_poly : u x =
        fun τ : ℝ ↦ (Polynomial.C (x ^ 2) - Polynomial.C (2 * x) * Polynomial.X +
          Polynomial.C 1 * Polynomial.X ^ 2).eval τ := funext fun τ ↦ by
      simp [u]
      ring
    have hud : UniqueDiffOn ℝ (Set.Icc t0 (t0 + dt)) := uniqueDiffOn_Icc (by linarith)
    have hux_cd : ContDiff ℝ ∞ (u x) := hu_smooth.comp (contDiff_const.prodMk contDiff_id)
    have hid : iteratedDerivWithin 3 (u x) (Set.Icc t0 (t0 + dt)) s = iteratedDeriv 3 (u x) s := by
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDeriv_eq_iteratedFDeriv,
        iteratedFDerivWithin_eq_iteratedFDeriv hud (hux_cd.of_le (by simp)).contDiffAt hs]
    rw [hid]
    have h3 : iteratedDeriv 3 (u x) s = 0 := by
      rw [hux_poly]
      have hd3 : (Polynomial.derivative^[3]
          (Polynomial.C (x ^ 2) - Polynomial.C (2 * x) * Polynomial.X +
            Polynomial.C 1 * Polynomial.X ^ 2)) = 0 := by
        refine Polynomial.iterate_derivative_eq_zero ?_
        have h1 :
            (Polynomial.C (x ^ 2) - Polynomial.C (2 * x) * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le ((Polynomial.natDegree_C _).le.trans (by omega))
              ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
        have h2 : (Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
          (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
        exact ((Polynomial.natDegree_add_le _ _).trans
          (max_le (h1.trans (by omega)) h2)).trans_lt (by norm_num)
      have hiter : ∀ k : ℕ, iteratedDeriv k (fun τ : ℝ ↦
          (Polynomial.C (x ^ 2) - Polynomial.C (2 * x) * Polynomial.X +
            Polynomial.C 1 * Polynomial.X ^ 2).eval τ) =
          fun τ ↦ (Polynomial.derivative^[k]
            (Polynomial.C (x ^ 2) - Polynomial.C (2 * x) * Polynomial.X +
              Polynomial.C 1 * Polynomial.X ^ 2)).eval τ := fun k ↦ by
        induction k with
        | zero => rfl
        | succ k ihk =>
          ext τ
          rw [iteratedDeriv_succ, ihk, Function.iterate_succ_apply']
          exact (Polynomial.hasDerivAt _ τ).deriv
      rw [hiter 3, hd3]
      simp
    rw [h3, norm_zero]
  have hle := norm_sub_smul_taylorTimeAvg_pde_le (N := 1) hu_smooth hu_smooth hpde hdt hB
  simp only [zero_mul, zero_div, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

end Witnesses

end Papers.arxiv_2207_02954
