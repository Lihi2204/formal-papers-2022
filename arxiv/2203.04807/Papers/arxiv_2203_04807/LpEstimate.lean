module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_04807.Basic
public import Papers.arxiv_2203_04807.LpIdentity

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# $L^{2/\lambda}$ Energy Estimates, Conservation Identities, and Characteristic Triangle Bounds

This module proves the pointwise flux-divergence identities for $|R|^p$ and $|S|^p$
($p = 2/\lambda$), the exponential $L^{2/\lambda}$ energy bound of Lemma 2.2,
and the characteristic triangle $\triangle_\varepsilon$ integral identity and estimate
(, eq. (3.8)) for classical solutions to the 1D quasilinear wave equation
$$u_{tt} = c(u)^2 u_{xx} + \lambda c(u) c'(u) (u_x)^2.$$

## Main declarations

* `Papers.arxiv_2203_04807.dt_abs_rpow_riemannR_sub_dx_flux`,
  `Papers.arxiv_2203_04807.dt_abs_rpow_riemannS_add_dx_flux`: pointwise flux-divergence
  identities (eqs. (2.9) and (2.10)) for $|R|^p$ and $|S|^p$ when $p \ge 2$.
* `Papers.arxiv_2203_04807.flux_sum_conservation`,
  `Papers.arxiv_2203_04807.flux_diff_conservation`: summed and subtracted conservation-type
  identities (eqs. (2.11) and (4.3) / ) for $p = 2 / \lambda$ ($0 < \lambda \le 1$).
* `Papers.arxiv_2203_04807.riemannLpEnergy`,
  `Papers.arxiv_2203_04807.riemannLpEnergy_le_exp`: spatial $L^{2/\lambda}$ energy functional
  $\int_{\mathbb{R}} (|R(t, x)|^{2/\lambda} + |S(t, x)|^{2/\lambda})\,dx$ and the Grönwall-type
  bound of Lemma 2.2.
* `Papers.arxiv_2203_04807.charTriangle_lp_identity`: exact flux identity on a characteristic
  triangle $\triangle_\varepsilon$ (eq. (3.8), ).

## Source correspondence

- – (eqs. (2.9)–(2.11)):
  `dt_abs_rpow_riemannR_sub_dx_flux`, `dt_abs_rpow_riemannS_add_dx_flux`, `flux_sum_conservation`.
-  (Lemma 2.2, eq. (2.12)): `riemannLpEnergy`, `riemannLpEnergy_le_exp`.
-  (eq. (3.8)): `charTriangle_lp_identity`.
-  (eq. (4.3)): `flux_diff_conservation`.

## Formalization Notes

- In Section 4.1 (line 674 of `main.tex`), eq. `\eqref{zz-in}` prints an extraneous integral sign
  $\int_{\mathbb{R}}$ on the right-hand side of the differential identity before integrating over
  $[t_1, t_2] \times (-\infty, x]$; `flux_diff_conservation` formalizes the pointwise identity
  obtained by subtracting eq. (2.9) from eq. (2.10).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2203_04807

/-! ### 1. Pointwise flux-divergence identities for $|R|^p$ and $|S|^p$ -/

section FluxIdentities

private lemma hasDerivAt_abs_rpow_riemannR_time {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun s ↦ |riemannR c u s x| ^ p)
      (p * |riemannR c u t x| ^ (p - 2) * riemannR c u t x * dt (riemannR c u) t x) t :=
  hasDerivAt_comp_abs_rpow hp <| hasDerivAt_dt_of_contDiffAt <|
    contDiffAt_riemannR (hsol.contDiffAt_u t ht x) (hsol.contDiffAt_c t ht x)

private lemma hasDerivAt_abs_rpow_riemannR_space {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun y ↦ |riemannR c u t y| ^ p)
      (p * |riemannR c u t x| ^ (p - 2) * riemannR c u t x * dx (riemannR c u) t x) x :=
  hasDerivAt_comp_abs_rpow hp <| hasDerivAt_dx_of_contDiffAt <|
    contDiffAt_riemannR (hsol.contDiffAt_u t ht x) (hsol.contDiffAt_c t ht x)

private lemma hasDerivAt_abs_rpow_riemannS_time {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun s ↦ |riemannS c u s x| ^ p)
      (p * |riemannS c u t x| ^ (p - 2) * riemannS c u t x * dt (riemannS c u) t x) t :=
  hasDerivAt_comp_abs_rpow hp <| hasDerivAt_dt_of_contDiffAt <|
    contDiffAt_riemannS (hsol.contDiffAt_u t ht x) (hsol.contDiffAt_c t ht x)

private lemma hasDerivAt_abs_rpow_riemannS_space {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun y ↦ |riemannS c u t y| ^ p)
      (p * |riemannS c u t x| ^ (p - 2) * riemannS c u t x * dx (riemannS c u) t x) x :=
  hasDerivAt_comp_abs_rpow hp <| hasDerivAt_dx_of_contDiffAt <|
    contDiffAt_riemannS (hsol.contDiffAt_u t ht x) (hsol.contDiffAt_c t ht x)

private lemma hasDerivAt_c_space {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {t : ℝ} (hsol : IsClassicalWaveSol c lam I u) (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun y ↦ c (u t y)) (deriv c (u t x) * dx u t x) x :=
  ((hsol.contDiffAt_c t ht x).differentiableAt (by norm_num)).hasDerivAt.comp x
    (hasDerivAt_dx_of_contDiffAt ((hsol.contDiffAt_u t ht x).of_le (by norm_num)))

private lemma hasDerivAt_flux_riemannR_space {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun y ↦ c (u t y) * |riemannR c u t y| ^ p)
      (deriv c (u t x) * dx u t x * |riemannR c u t x| ^ p +
        c (u t x) * (p * |riemannR c u t x| ^ (p - 2) *
          riemannR c u t x * dx (riemannR c u) t x)) x :=
  (hasDerivAt_c_space hsol ht x).mul (hasDerivAt_abs_rpow_riemannR_space hp hsol ht x)

private lemma hasDerivAt_flux_riemannS_space {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) (x : ℝ) :
    HasDerivAt (fun y ↦ c (u t y) * |riemannS c u t y| ^ p)
      (deriv c (u t x) * dx u t x * |riemannS c u t x| ^ p +
        c (u t x) * (p * |riemannS c u t x| ^ (p - 2) *
          riemannS c u t x * dx (riemannS c u) t x)) x :=
  (hasDerivAt_c_space hsol ht x).mul (hasDerivAt_abs_rpow_riemannS_space hp hsol ht x)

/-- Pointwise flux-divergence identity for `|R|^p` (eq. (2.9), ) when `p ≥ 2` and
`c(u(t, x)) ≠ 0`. -/
theorem dt_abs_rpow_riemannR_sub_dx_flux {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t x : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) (hc : c (u t x) ≠ 0) :
    (1 / p) * (dt (fun s y ↦ |riemannR c u s y| ^ p) t x -
        dx (fun s y ↦ c (u s y) * |riemannR c u s y| ^ p) t x) =
      deriv c (u t x) / c (u t x) *
        (-(1 / (2 * p)) * (riemannR c u t x - riemannS c u t x) * |riemannR c u t x| ^ p +
          (1 / 2) * (riemannR c u t x * riemannS c u t x - (riemannS c u t x) ^ 2) *
            |riemannR c u t x| ^ (p - 2) * riemannR c u t x +
          (lam / 4) * (riemannR c u t x - riemannS c u t x) ^ 2 *
            |riemannR c u t x| ^ (p - 2) * riemannR c u t x) := by
  have hp0 : p ≠ 0 := by linarith
  have hdt := (hasDerivAt_abs_rpow_riemannR_time hp hsol ht x).deriv
  have hdx := (hasDerivAt_flux_riemannR_space hp hsol ht x).deriv
  have hfs := firstOrder_R hsol ht hc
  have hux := dx_eq_sub_riemann_div hc
  rw [dt_apply, dx_apply, hdt, hdx, hux]
  have h1 :
      (1 / p) *
          (p * |riemannR c u t x| ^ (p - 2) * riemannR c u t x * dt (riemannR c u) t x -
            (deriv c (u t x) *
                ((riemannR c u t x - riemannS c u t x) / (2 * c (u t x))) *
                |riemannR c u t x| ^ p +
              c (u t x) * (p * |riemannR c u t x| ^ (p - 2) *
                riemannR c u t x * dx (riemannR c u) t x))) =
        |riemannR c u t x| ^ (p - 2) * riemannR c u t x *
            (dt (riemannR c u) t x - c (u t x) * dx (riemannR c u) t x) -
          (1 / (2 * p)) * (deriv c (u t x) / c (u t x)) *
            (riemannR c u t x - riemannS c u t x) * |riemannR c u t x| ^ p := by
    field_simp [hp0, hc]
    ring
  rw [h1, hfs]
  field_simp [hp0, hc]
  ring

/-- Pointwise flux-divergence identity for `|S|^p` (eq. (2.10), ) when `p ≥ 2` and
`c(u(t, x)) ≠ 0`. -/
theorem dt_abs_rpow_riemannS_add_dx_flux {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {p t x : ℝ} (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam I u)
    (ht : t ∈ I) (hc : c (u t x) ≠ 0) :
    (1 / p) * (dt (fun s y ↦ |riemannS c u s y| ^ p) t x +
        dx (fun s y ↦ c (u s y) * |riemannS c u s y| ^ p) t x) =
      deriv c (u t x) / c (u t x) *
        (-(1 / (2 * p)) * (riemannS c u t x - riemannR c u t x) * |riemannS c u t x| ^ p +
          (1 / 2) * (riemannS c u t x * riemannR c u t x - (riemannR c u t x) ^ 2) *
            |riemannS c u t x| ^ (p - 2) * riemannS c u t x +
          (lam / 4) * (riemannS c u t x - riemannR c u t x) ^ 2 *
            |riemannS c u t x| ^ (p - 2) * riemannS c u t x) := by
  have hp0 : p ≠ 0 := by linarith
  have hdt := (hasDerivAt_abs_rpow_riemannS_time hp hsol ht x).deriv
  have hdx := (hasDerivAt_flux_riemannS_space hp hsol ht x).deriv
  have hfs := firstOrder_S hsol ht hc
  have hux := dx_eq_sub_riemann_div hc
  rw [dt_apply, dx_apply, hdt, hdx, hux]
  have h1 :
      (1 / p) *
          (p * |riemannS c u t x| ^ (p - 2) * riemannS c u t x * dt (riemannS c u) t x +
            (deriv c (u t x) *
                ((riemannR c u t x - riemannS c u t x) / (2 * c (u t x))) *
                |riemannS c u t x| ^ p +
              c (u t x) * (p * |riemannS c u t x| ^ (p - 2) *
                riemannS c u t x * dx (riemannS c u) t x))) =
        |riemannS c u t x| ^ (p - 2) * riemannS c u t x *
            (dt (riemannS c u) t x + c (u t x) * dx (riemannS c u) t x) -
          (1 / (2 * p)) * (deriv c (u t x) / c (u t x)) *
            (riemannS c u t x - riemannR c u t x) * |riemannS c u t x| ^ p := by
    field_simp [hp0, hc]
    ring
  rw [h1, hfs]
  field_simp [hp0, hc]
  ring

lemma two_le_two_div {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    2 ≤ 2 / lam := by
  rw [le_div_iff₀ hlam0]
  linarith

/-- Summed conservation-type identity (eq. (2.11)) for `p = 2 / λ` (`0 < λ ≤ 1`). -/
theorem flux_sum_conservation {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {t x : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam I u) (ht : t ∈ I) (hc : c (u t x) ≠ 0) :
    (1 / (2 / lam)) *
        (dt (fun s y ↦ |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) t x -
          dx (fun s y ↦
            c (u s y) * (|riemannR c u s y| ^ (2 / lam) - |riemannS c u s y| ^ (2 / lam))) t x) =
      (1 / 2 - lam / 4) * (deriv c (u t x) / c (u t x)) *
        riemannR c u t x * riemannS c u t x * (riemannR c u t x - riemannS c u t x) *
        (|riemannR c u t x| ^ (2 / lam - 2) - |riemannS c u t x| ^ (2 / lam - 2)) := by
  have hp := two_le_two_div hlam0 hlam1
  have hR_t := hasDerivAt_abs_rpow_riemannR_time hp hsol ht x
  have hS_t := hasDerivAt_abs_rpow_riemannS_time hp hsol ht x
  have hR_x := hasDerivAt_flux_riemannR_space hp hsol ht x
  have hS_x := hasDerivAt_flux_riemannS_space hp hsol ht x
  have hdt_add :
      dt (fun s y ↦ |riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam)) t x =
        dt (fun s y ↦ |riemannR c u s y| ^ (2 / lam)) t x +
          dt (fun s y ↦ |riemannS c u s y| ^ (2 / lam)) t x := by
    rw [dt_apply, dt_apply, dt_apply]
    exact deriv_add hR_t.differentiableAt hS_t.differentiableAt
  have hdx_sub :
      dx (fun s y ↦
          c (u s y) * (|riemannR c u s y| ^ (2 / lam) - |riemannS c u s y| ^ (2 / lam))) t x =
        dx (fun s y ↦ c (u s y) * |riemannR c u s y| ^ (2 / lam)) t x -
          dx (fun s y ↦ c (u s y) * |riemannS c u s y| ^ (2 / lam)) t x := by
    have hfun :
        (fun y ↦
            c (u t y) * (|riemannR c u t y| ^ (2 / lam) - |riemannS c u t y| ^ (2 / lam))) =
          fun y ↦
            c (u t y) * |riemannR c u t y| ^ (2 / lam) -
              c (u t y) * |riemannS c u t y| ^ (2 / lam) := by
      ext y; ring
    rw [dx_apply, dx_apply, dx_apply, hfun]
    exact deriv_sub hR_x.differentiableAt hS_x.differentiableAt
  rw [hdt_add, hdx_sub]
  have hcomb :
      (1 / (2 / lam)) *
          ((dt (fun s y ↦ |riemannR c u s y| ^ (2 / lam)) t x +
              dt (fun s y ↦ |riemannS c u s y| ^ (2 / lam)) t x) -
            (dx (fun s y ↦ c (u s y) * |riemannR c u s y| ^ (2 / lam)) t x -
              dx (fun s y ↦ c (u s y) * |riemannS c u s y| ^ (2 / lam)) t x)) =
        (1 / (2 / lam)) *
            (dt (fun s y ↦ |riemannR c u s y| ^ (2 / lam)) t x -
              dx (fun s y ↦ c (u s y) * |riemannR c u s y| ^ (2 / lam)) t x) +
          (1 / (2 / lam)) *
            (dt (fun s y ↦ |riemannS c u s y| ^ (2 / lam)) t x +
              dx (fun s y ↦ c (u s y) * |riemannS c u s y| ^ (2 / lam)) t x) := by
    ring
  rw [hcomb, dt_abs_rpow_riemannR_sub_dx_flux hp hsol ht hc,
    dt_abs_rpow_riemannS_add_dx_flux hp hsol ht hc, ← mul_add,
    flux_sum_direct_identity (riemannR c u t x) (riemannS c u t x) hlam0]
  ring

/-- Subtracted conservation-type identity (eq. (4.3), ) for `p = 2 / λ`
(`0 < λ ≤ 1`). -/
theorem flux_diff_conservation {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} {t x : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam I u) (ht : t ∈ I) (hc : c (u t x) ≠ 0) :
    (1 / (2 / lam)) *
        (dt (fun s y ↦ |riemannS c u s y| ^ (2 / lam) - |riemannR c u s y| ^ (2 / lam)) t x +
          dx (fun s y ↦
            c (u s y) * (|riemannS c u s y| ^ (2 / lam) + |riemannR c u s y| ^ (2 / lam))) t x) =
      (1 / 2 - lam / 4) * (deriv c (u t x) / c (u t x)) *
        riemannR c u t x * riemannS c u t x * (riemannS c u t x - riemannR c u t x) *
        (|riemannR c u t x| ^ (2 / lam - 2) + |riemannS c u t x| ^ (2 / lam - 2)) := by
  have hp := two_le_two_div hlam0 hlam1
  have hR_t := hasDerivAt_abs_rpow_riemannR_time hp hsol ht x
  have hS_t := hasDerivAt_abs_rpow_riemannS_time hp hsol ht x
  have hR_x := hasDerivAt_flux_riemannR_space hp hsol ht x
  have hS_x := hasDerivAt_flux_riemannS_space hp hsol ht x
  have hdt_sub :
      dt (fun s y ↦ |riemannS c u s y| ^ (2 / lam) - |riemannR c u s y| ^ (2 / lam)) t x =
        dt (fun s y ↦ |riemannS c u s y| ^ (2 / lam)) t x -
          dt (fun s y ↦ |riemannR c u s y| ^ (2 / lam)) t x := by
    rw [dt_apply, dt_apply, dt_apply]
    exact deriv_sub hS_t.differentiableAt hR_t.differentiableAt
  have hdx_add :
      dx (fun s y ↦
          c (u s y) * (|riemannS c u s y| ^ (2 / lam) + |riemannR c u s y| ^ (2 / lam))) t x =
        dx (fun s y ↦ c (u s y) * |riemannS c u s y| ^ (2 / lam)) t x +
          dx (fun s y ↦ c (u s y) * |riemannR c u s y| ^ (2 / lam)) t x := by
    have hfun :
        (fun y ↦
            c (u t y) * (|riemannS c u t y| ^ (2 / lam) + |riemannR c u t y| ^ (2 / lam))) =
          fun y ↦
            c (u t y) * |riemannS c u t y| ^ (2 / lam) +
              c (u t y) * |riemannR c u t y| ^ (2 / lam) := by
      ext y; ring
    rw [dx_apply, dx_apply, dx_apply, hfun]
    exact deriv_add hS_x.differentiableAt hR_x.differentiableAt
  rw [hdt_sub, hdx_add]
  have hcomb :
      (1 / (2 / lam)) *
          ((dt (fun s y ↦ |riemannS c u s y| ^ (2 / lam)) t x -
              dt (fun s y ↦ |riemannR c u s y| ^ (2 / lam)) t x) +
            (dx (fun s y ↦ c (u s y) * |riemannS c u s y| ^ (2 / lam)) t x +
              dx (fun s y ↦ c (u s y) * |riemannR c u s y| ^ (2 / lam)) t x)) =
        (1 / (2 / lam)) *
            (dt (fun s y ↦ |riemannS c u s y| ^ (2 / lam)) t x +
              dx (fun s y ↦ c (u s y) * |riemannS c u s y| ^ (2 / lam)) t x) -
          (1 / (2 / lam)) *
            (dt (fun s y ↦ |riemannR c u s y| ^ (2 / lam)) t x -
              dx (fun s y ↦ c (u s y) * |riemannR c u s y| ^ (2 / lam)) t x) := by
    ring
  rw [hcomb, dt_abs_rpow_riemannS_add_dx_flux hp hsol ht hc,
    dt_abs_rpow_riemannR_sub_dx_flux hp hsol ht hc, ← mul_sub,
    flux_diff_direct_identity (riemannR c u t x) (riemannS c u t x) hlam0]
  ring

end FluxIdentities

/-! ### 2. Joint continuity helpers and spatial $L^{2/\lambda}$ energy bound (Lemma 2.2) -/

section SpatialEnergy

lemma continuousOn_riemannR_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry (riemannR c u)) (I ×ˢ univ) := fun p hp ↦
  (contDiffAt_riemannR (hsol.contDiffAt_u p.1 hp.1 p.2)
    (hsol.contDiffAt_c p.1 hp.1 p.2)).continuousAt.continuousWithinAt

lemma continuousOn_riemannS_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry (riemannS c u)) (I ×ˢ univ) := fun p hp ↦
  (contDiffAt_riemannS (hsol.contDiffAt_u p.1 hp.1 p.2)
    (hsol.contDiffAt_c p.1 hp.1 p.2)).continuousAt.continuousWithinAt

lemma continuousOn_deriv_c_comp {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv c (uncurry u p)) (I ×ˢ univ) := by
  intro p hp
  have hc_cont : ContinuousAt (deriv c) (uncurry u p) := by
    have hfd : ContinuousAt (fderiv ℝ c) (uncurry u p) :=
      ((hsol.contDiffAt_c p.1 hp.1 p.2).fderiv_right (m := 0) (by norm_num)).continuousAt
    have happ := ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp hfd
    have hfun : ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) ∘ fderiv ℝ c) = deriv c := by
      ext y; rfl
    rwa [hfun] at happ
  exact (hc_cont.comp (hsol.contDiffAt_u p.1 hp.1 p.2).continuousAt).continuousWithinAt

private lemma continuousOn_snd_fderiv_eval {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) (v w : ℝ × ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) p v w) (I ×ˢ univ) := by
  intro p hp
  have h2 : ContinuousAt (fderiv ℝ (fderiv ℝ (uncurry f))) p :=
    (((hf p.1 hp.1 p.2).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
  have hv : ContinuousAt (fun q : ℝ × ℝ ↦ fderiv ℝ (fderiv ℝ (uncurry f)) q v) p :=
    ((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℝ) v).continuous.continuousAt).comp h2
  exact (((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt).comp hv).continuousWithinAt

private lemma continuousOn_dtt_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dtt f)) (I ×ˢ univ) := by
  refine (continuousOn_snd_fderiv_eval hf (1, 0) (1, 0)).congr fun p hp ↦ ?_
  have hfp := hf p.1 hp.1 p.2
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) p :=
    (hfp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (uncurry f) q := hfp.eventually (by norm_num)
  have hA : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (uncurry f) q (1, 0))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (uncurry f)) p)) p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt).comp p hfd_diff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ dt f s p.2)
      (fderiv ℝ (fderiv ℝ (uncurry f)) p (1, 0) (1, 0)) p.1 := by
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ (uncurry f) (s, p.2) (1, 0))
        (fderiv ℝ (fderiv ℝ (uncurry f)) p (1, 0) (1, 0)) p.1 := by
      convert (hA.comp p.1
        ((hasDerivAt_id' p.1).hasFDerivAt.prodMk
          (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt using 1
      · rfl
      · simp
    refine hcomp.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with s hs
    have hs' : ContDiffAt ℝ 2 (uncurry f) (s, p.2) := hs
    have hd := hs'.differentiableAt (by norm_num)
    have ht := (hd.hasFDerivAt.comp s
      ((hasDerivAt_id' s).hasFDerivAt.prodMk
        (hasDerivAt_const s p.2).hasFDerivAt)).hasDerivAt
    exact ht.deriv.trans (by simp)
  change dt (dt f) p.1 p.2 = _
  rw [dt_apply, h1.deriv]

private lemma continuousOn_dtx_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dtx f)) (I ×ˢ univ) := by
  refine (continuousOn_snd_fderiv_eval hf (1, 0) (0, 1)).congr fun p hp ↦ ?_
  have hfp := hf p.1 hp.1 p.2
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) p :=
    (hfp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (uncurry f) q := hfp.eventually (by norm_num)
  have hA : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (uncurry f) q (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (uncurry f)) p)) p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp p hfd_diff.hasFDerivAt
  have h1 : HasDerivAt (fun s ↦ dx f s p.2)
      (fderiv ℝ (fderiv ℝ (uncurry f)) p (1, 0) (0, 1)) p.1 := by
    have hcomp : HasDerivAt (fun s ↦ fderiv ℝ (uncurry f) (s, p.2) (0, 1))
        (fderiv ℝ (fderiv ℝ (uncurry f)) p (1, 0) (0, 1)) p.1 := by
      convert (hA.comp p.1
        ((hasDerivAt_id' p.1).hasFDerivAt.prodMk
          (hasDerivAt_const p.1 p.2).hasFDerivAt)).hasDerivAt using 1
      · rfl
      · simp
    refine hcomp.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun s : ℝ ↦ (s, p.2)) p.1 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with s hs
    have hs' : ContDiffAt ℝ 2 (uncurry f) (s, p.2) := hs
    have hd := hs'.differentiableAt (by norm_num)
    have hx := (hd.hasFDerivAt.comp p.2
      ((hasDerivAt_const p.2 s).hasFDerivAt.prodMk
        (hasDerivAt_id' p.2).hasFDerivAt)).hasDerivAt
    exact hx.deriv.trans (by simp)
  change dt (dx f) p.1 p.2 = _
  rw [dt_apply, h1.deriv]

private lemma continuousOn_dxt_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dxt f)) (I ×ˢ univ) := by
  refine (continuousOn_dtx_of_contDiffAt hf).congr fun p hp ↦ ?_
  exact (dtx_eq_dxt (hf p.1 hp.1 p.2)).symm

private lemma continuousOn_dxx_of_contDiffAt {f : ℝ → ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ t ∈ I, ∀ x : ℝ, ContDiffAt ℝ 2 (uncurry f) (t, x)) :
    ContinuousOn (uncurry (dxx f)) (I ×ˢ univ) := by
  refine (continuousOn_snd_fderiv_eval hf (0, 1) (0, 1)).congr fun p hp ↦ ?_
  have hfp := hf p.1 hp.1 p.2
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (uncurry f)) p :=
    (hfp.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 (uncurry f) q := hfp.eventually (by norm_num)
  have hA : HasFDerivAt (fun q : ℝ × ℝ ↦ fderiv ℝ (uncurry f) q (0, 1))
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ (uncurry f)) p)) p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt).comp p hfd_diff.hasFDerivAt
  have h1 : HasDerivAt (fun y ↦ dx f p.1 y)
      (fderiv ℝ (fderiv ℝ (uncurry f)) p (0, 1) (0, 1)) p.2 := by
    have hcomp : HasDerivAt (fun y ↦ fderiv ℝ (uncurry f) (p.1, y) (0, 1))
        (fderiv ℝ (fderiv ℝ (uncurry f)) p (0, 1) (0, 1)) p.2 := by
      convert (hA.comp p.2
        ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
          (hasDerivAt_id' p.2).hasFDerivAt)).hasDerivAt using 1
      · rfl
      · simp
    refine hcomp.congr_of_eventuallyEq ?_
    have hcont : ContinuousAt (fun y : ℝ ↦ (p.1, y)) p.2 := by fun_prop
    filter_upwards [hcont.preimage_mem_nhds hev] with y hy
    have hy' : ContDiffAt ℝ 2 (uncurry f) (p.1, y) := hy
    have hd := hy'.differentiableAt (by norm_num)
    have hx := (hd.hasFDerivAt.comp y
      ((hasDerivAt_const y p.1).hasFDerivAt.prodMk
        (hasDerivAt_id' y).hasFDerivAt)).hasDerivAt
    exact hx.deriv.trans (by simp)
  change dx (dx f) p.1 p.2 = _
  rw [dx_apply, h1.deriv]

private lemma hasDerivAt_add_deriv {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t + g t) (deriv (fun t ↦ f t + g t) x) x := by
  have h : HasDerivAt (fun t ↦ f t + g t) (f' + g') x := by convert hf.add hg
  rwa [h.deriv]

private lemma hasDerivAt_sub_deriv {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f t - g t) (deriv (fun t ↦ f t - g t) x) x := by
  have h : HasDerivAt (fun t ↦ f t - g t) (f' - g') x := by convert hf.sub hg
  rwa [h.deriv]

private lemma deriv_add_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    deriv (fun t ↦ f t + g t) x = f' + g' :=
  (hf.add hg).deriv

private lemma deriv_sub_eq {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    deriv (fun t ↦ f t - g t) x = f' - g' :=
  (hf.sub hg).deriv

private lemma continuousOn_dt_riemannR_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry (dt (riemannR c u))) (I ×ˢ univ) := by
  have hdtt := continuousOn_dtt_of_contDiffAt hsol.contDiffAt_u
  have hdtx := continuousOn_dtx_of_contDiffAt hsol.contDiffAt_u
  have hdtu := continuousOn_uncurry_dt_of_contDiffAt hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc' := continuousOn_deriv_c_comp hsol
  have hc := hsol.continuousOn_c_comp
  refine ((hdtt.add ((hc'.mul hdtu).mul hdxu)).add (hc.mul hdtx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dtt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun s ↦ c (u s p.2) * dx u s p.2)
        (deriv c (u p.1 p.2) * dt u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dtx u p.1 p.2)
        p.1 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.1
      (hasDerivAt_dt_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dtx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.add_apply, Pi.mul_apply]
  rw [dt_apply]
  simp only [riemannR_apply]
  rw [deriv_add_eq h1 h2]
  ring

private lemma continuousOn_dt_riemannS_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry (dt (riemannS c u))) (I ×ˢ univ) := by
  have hdtt := continuousOn_dtt_of_contDiffAt hsol.contDiffAt_u
  have hdtx := continuousOn_dtx_of_contDiffAt hsol.contDiffAt_u
  have hdtu := continuousOn_uncurry_dt_of_contDiffAt hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc' := continuousOn_deriv_c_comp hsol
  have hc := hsol.continuousOn_c_comp
  refine ((hdtt.sub ((hc'.mul hdtu).mul hdxu)).sub (hc.mul hdtx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dtt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun s ↦ c (u s p.2) * dx u s p.2)
        (deriv c (u p.1 p.2) * dt u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dtx u p.1 p.2)
        p.1 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.1
      (hasDerivAt_dt_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dtx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.sub_apply, Pi.mul_apply]
  rw [dt_apply]
  simp only [riemannS_apply]
  rw [deriv_sub_eq h1 h2]
  ring

private lemma continuousOn_dx_riemannR_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry (dx (riemannR c u))) (I ×ˢ univ) := by
  have hdxt := continuousOn_dxt_of_contDiffAt hsol.contDiffAt_u
  have hdxx := continuousOn_dxx_of_contDiffAt hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc' := continuousOn_deriv_c_comp hsol
  have hc := hsol.continuousOn_c_comp
  refine ((hdxt.add ((hc'.mul hdxu).mul hdxu)).add (hc.mul hdxx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dxt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun y ↦ c (u p.1 y) * dx u p.1 y)
        (deriv c (u p.1 p.2) * dx u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dxx u p.1 p.2)
        p.2 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.2
      (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dxx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  rw [dx_apply]
  simp only [riemannR_apply]
  rw [deriv_add_eq h1 h2]
  ring

private lemma continuousOn_dx_riemannS_of_sol {c : ℝ → ℝ} {lam : ℝ} {I : Set ℝ}
    {u : ℝ → ℝ → ℝ} (hsol : IsClassicalWaveSol c lam I u) :
    ContinuousOn (uncurry (dx (riemannS c u))) (I ×ˢ univ) := by
  have hdxt := continuousOn_dxt_of_contDiffAt hsol.contDiffAt_u
  have hdxx := continuousOn_dxx_of_contDiffAt hsol.contDiffAt_u
  have hdxu := continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u
  have hc' := continuousOn_deriv_c_comp hsol
  have hc := hsol.continuousOn_c_comp
  refine ((hdxt.sub ((hc'.mul hdxu).mul hdxu)).sub (hc.mul hdxx)).congr fun p hp ↦ ?_
  have hu := hsol.contDiffAt_u p.1 hp.1 p.2
  have hcc := hsol.contDiffAt_c p.1 hp.1 p.2
  have h1 := hasDerivAt_dxt_of_contDiffAt hu
  have h2 :
      HasDerivAt (fun y ↦ c (u p.1 y) * dx u p.1 y)
        (deriv c (u p.1 p.2) * dx u p.1 p.2 * dx u p.1 p.2 + c (u p.1 p.2) * dxx u p.1 p.2)
        p.2 :=
    ((hcc.differentiableAt (by norm_num)).hasDerivAt.comp p.2
      (hasDerivAt_dx_of_contDiffAt (hu.of_le (by norm_num)))).mul
      (hasDerivAt_dxx_of_contDiffAt hu)
  dsimp only [uncurry, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  rw [dx_apply]
  simp only [riemannS_apply]
  rw [deriv_sub_eq h1 h2]
  ring

/-- Joint continuity of `(x, t) ↦ |R(t, x)|^p + |S(t, x)|^p` on `ℝ × [0, T']` for `p ≥ 2`. -/
lemma continuousOn_abs_rpow_sum_swap {c : ℝ → ℝ} {lam T' p : ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam (Icc 0 T') u) :
    ContinuousOn
      (uncurry fun x t ↦ |riemannR c u t x| ^ p + |riemannS c u t x| ^ p)
      (univ ×ˢ Icc 0 T') := by
  have hp0 : 0 ≤ p := by linarith
  have hswap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) (univ ×ˢ Icc 0 T') (Icc 0 T' ×ˢ univ) :=
    fun q hq ↦ ⟨hq.2, mem_univ _⟩
  have hR : ContinuousOn (fun q : ℝ × ℝ ↦ |riemannR c u q.2 q.1| ^ p) (univ ×ˢ Icc 0 T') :=
    ((continuousOn_riemannR_of_sol hsol).comp hswap.continuousOn hmaps).norm.rpow_const
      fun _ _ ↦ Or.inr hp0
  have hS : ContinuousOn (fun q : ℝ × ℝ ↦ |riemannS c u q.2 q.1| ^ p) (univ ×ˢ Icc 0 T') :=
    ((continuousOn_riemannS_of_sol hsol).comp hswap.continuousOn hmaps).norm.rpow_const
      fun _ _ ↦ Or.inr hp0
  exact hR.add hS

/-- Joint continuity of `(x, t) ↦ dt (fun s y ↦ |R(s, y)|^p + |S(s, y)|^p) t x` on
`ℝ × [0, T']` for `p ≥ 2`. -/
lemma continuousOn_dt_abs_rpow_sum_swap {c : ℝ → ℝ} {lam T' p : ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam (Icc 0 T') u) :
    ContinuousOn
      (uncurry fun x t ↦
        dt (fun s y ↦ |riemannR c u s y| ^ p + |riemannS c u s y| ^ p) t x)
      (univ ×ˢ Icc 0 T') := by
  have hswap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) (univ ×ˢ Icc 0 T') (Icc 0 T' ×ˢ univ) :=
    fun q hq ↦ ⟨hq.2, mem_univ _⟩
  have hR : ContinuousOn (fun q : ℝ × ℝ ↦ riemannR c u q.2 q.1) (univ ×ˢ Icc 0 T') :=
    (continuousOn_riemannR_of_sol hsol).comp hswap.continuousOn hmaps
  have hS : ContinuousOn (fun q : ℝ × ℝ ↦ riemannS c u q.2 q.1) (univ ×ˢ Icc 0 T') :=
    (continuousOn_riemannS_of_sol hsol).comp hswap.continuousOn hmaps
  have hdtR : ContinuousOn (fun q : ℝ × ℝ ↦ dt (riemannR c u) q.2 q.1) (univ ×ˢ Icc 0 T') :=
    (continuousOn_dt_riemannR_of_sol hsol).comp hswap.continuousOn hmaps
  have hdtS : ContinuousOn (fun q : ℝ × ℝ ↦ dt (riemannS c u) q.2 q.1) (univ ×ˢ Icc 0 T') :=
    (continuousOn_dt_riemannS_of_sol hsol).comp hswap.continuousOn hmaps
  have hpowR :
      ContinuousOn (fun q : ℝ × ℝ ↦ |riemannR c u q.2 q.1| ^ (p - 2) * riemannR c u q.2 q.1)
        (univ ×ˢ Icc 0 T') :=
    (continuous_abs_rpow_mul_self hp).comp_continuousOn hR
  have hpowS :
      ContinuousOn (fun q : ℝ × ℝ ↦ |riemannS c u q.2 q.1| ^ (p - 2) * riemannS c u q.2 q.1)
        (univ ×ˢ Icc 0 T') :=
    (continuous_abs_rpow_mul_self hp).comp_continuousOn hS
  have htot :=
    ((continuousOn_const (c := p) |>.mul hpowR).mul hdtR).add
      ((continuousOn_const (c := p) |>.mul hpowS).mul hdtS)
  refine htot.congr fun q hq ↦ ?_
  have hR_t := hasDerivAt_abs_rpow_riemannR_time hp hsol hq.2 q.1
  have hS_t := hasDerivAt_abs_rpow_riemannS_time hp hsol hq.2 q.1
  dsimp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, uncurry]
  rw [dt_apply]
  rw [deriv_add_eq hR_t hS_t]
  ring

private lemma continuousOn_dx_flux_diff_swap {c : ℝ → ℝ} {lam T' p : ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 2 ≤ p) (hsol : IsClassicalWaveSol c lam (Icc 0 T') u) :
    ContinuousOn
      (uncurry fun x t ↦
        dx (fun s y ↦ c (u s y) * (|riemannR c u s y| ^ p - |riemannS c u s y| ^ p)) t x)
      (univ ×ˢ Icc 0 T') := by
  have hp0 : 0 ≤ p := by linarith
  have hswap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
  have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) (univ ×ˢ Icc 0 T') (Icc 0 T' ×ˢ univ) :=
    fun q hq ↦ ⟨hq.2, mem_univ _⟩
  have hR := (continuousOn_riemannR_of_sol hsol).comp hswap.continuousOn hmaps
  have hS := (continuousOn_riemannS_of_sol hsol).comp hswap.continuousOn hmaps
  have hdxR := (continuousOn_dx_riemannR_of_sol hsol).comp hswap.continuousOn hmaps
  have hdxS := (continuousOn_dx_riemannS_of_sol hsol).comp hswap.continuousOn hmaps
  have hdxu := (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).comp
    hswap.continuousOn hmaps
  have hc' := (continuousOn_deriv_c_comp hsol).comp hswap.continuousOn hmaps
  have hc := hsol.continuousOn_c_comp.comp hswap.continuousOn hmaps
  have hpowR := (continuous_abs_rpow_mul_self hp).comp_continuousOn hR
  have hpowS := (continuous_abs_rpow_mul_self hp).comp_continuousOn hS
  have htot :=
    (((hc'.mul hdxu).mul (hR.norm.rpow_const fun _ _ ↦ Or.inr hp0)).add
      (hc.mul ((continuousOn_const (c := p) |>.mul hpowR).mul hdxR))).sub
    (((hc'.mul hdxu).mul (hS.norm.rpow_const fun _ _ ↦ Or.inr hp0)).add
      (hc.mul ((continuousOn_const (c := p) |>.mul hpowS).mul hdxS)))
  refine htot.congr fun q hq ↦ ?_
  have hR_x := hasDerivAt_flux_riemannR_space hp hsol hq.2 q.1
  have hS_x := hasDerivAt_flux_riemannS_space hp hsol hq.2 q.1
  have hfun :
      (fun y ↦ c (u q.2 y) * (|riemannR c u q.2 y| ^ p - |riemannS c u q.2 y| ^ p)) =
        fun y ↦ c (u q.2 y) * |riemannR c u q.2 y| ^ p -
          c (u q.2 y) * |riemannS c u q.2 y| ^ p := by
    ext y; ring
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, uncurry]
  rw [dx_apply, hfun]
  rw [deriv_sub_eq hR_x hS_x, Real.norm_eq_abs, Real.norm_eq_abs]
  ring

/-- Spatial $L^p$ energy functional `∫ x : ℝ, (|R(t, x)|^p + |S(t, x)|^p)`. -/
def riemannLpEnergy (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (p t : ℝ) : ℝ :=
  ∫ x : ℝ, (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p)

theorem riemannLpEnergy_def (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (p t : ℝ) :
    riemannLpEnergy c u p t = ∫ x : ℝ, (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) := rfl

/-- `riemannLpEnergy` is always nonnegative. -/
theorem riemannLpEnergy_nonneg (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (p t : ℝ) :
    0 ≤ riemannLpEnergy c u p t :=
  integral_nonneg fun _ ↦
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- If `u(s, y) = 0` for all `s ∈ [0, T']` (`T' > 0`) and `|y| ≥ M` (`M > 0`), then at any
`t ∈ [0, T']` both `R(t, y)` and `S(t, y)` vanish for `|y| > M`. -/
lemma riemann_vanish_of_abs_gt {c : ℝ → ℝ} {lam T' M t y : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∀ s ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u s z = 0)
    (hT' : 0 < T') (ht : t ∈ Icc 0 T') (hy : M < |y|) :
    riemannR c u t y = 0 ∧ riemannS c u t y = 0 := by
  have hdt0 : dt u t y = 0 :=
    dt_eq_zero_of_abs_ge hsupp hT' ht hy.le
      (hasDerivAt_dt_of_contDiffAt
        ((hsol.contDiffAt_u t ht y).of_le (by norm_num))).differentiableAt
  have hdx0 : dx u t y = 0 := dx_eq_zero_of_abs_gt hsupp ht hy
  exact ⟨by rw [riemannR_apply, hdt0, hdx0]; ring, by rw [riemannS_apply, hdt0, hdx0]; ring⟩

/-- Boundary-inclusive version of `riemann_vanish_of_abs_gt`: if `u(s, z) = 0` for `|z| ≥ M`, then
both `R(t, y)` and `S(t, y)` vanish for `|y| ≥ M` as well. -/
lemma riemann_vanish_of_abs_ge {c : ℝ → ℝ} {lam T' M t y : ℝ} {u : ℝ → ℝ → ℝ}
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∀ s ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u s z = 0)
    (hT' : 0 < T') (ht : t ∈ Icc 0 T') (hy : M ≤ |y|) :
    riemannR c u t y = 0 ∧ riemannS c u t y = 0 := by
  rcases lt_or_eq_of_le hy with hgt | heq
  · exact riemann_vanish_of_abs_gt hsol hsupp hT' ht hgt
  · have hdt0 : dt u t y = 0 :=
      dt_eq_zero_of_abs_ge hsupp hT' ht hy
        (hasDerivAt_dt_of_contDiffAt
          ((hsol.contDiffAt_u t ht y).of_le (by norm_num))).differentiableAt
    have hdiff : DifferentiableAt ℝ (fun z ↦ u t z) y :=
      (hasDerivAt_dx_of_contDiffAt
        ((hsol.contDiffAt_u t ht y).of_le (by norm_num))).differentiableAt
    have hdx0 : dx u t y = 0 := by
      rcases eq_or_eq_neg_of_abs_eq heq.symm with rfl | rfl
      · have hev : (fun z ↦ u t z) =ᶠ[𝓝[>] y] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hzgt : y < z := hz
          exact hsupp t ht z (le_abs.mpr (Or.inl (by linarith)))
        have h1 : HasDerivWithinAt (fun z ↦ u t z) (dx u t y) (Ioi y) y :=
          hdiff.hasDerivAt.hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun z ↦ u t z) 0 (Ioi y) y :=
          (hasDerivWithinAt_const y (Ioi y) (0 : ℝ)).congr_of_eventuallyEq hev (hsupp t ht y hy)
        exact (uniqueDiffWithinAt_Ioi y).eq_deriv _ h1 h2
      · have hev : (fun z ↦ u t z) =ᶠ[𝓝[<] (-M)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hzlt : z < -M := hz
          exact hsupp t ht z (le_abs.mpr (Or.inr (by linarith)))
        have h1 : HasDerivWithinAt (fun z ↦ u t z) (dx u t (-M)) (Iio (-M)) (-M) :=
          hdiff.hasDerivAt.hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun z ↦ u t z) 0 (Iio (-M)) (-M) :=
          (hasDerivWithinAt_const (-M) (Iio (-M)) (0 : ℝ)).congr_of_eventuallyEq hev
            (hsupp t ht (-M) hy)
        exact (uniqueDiffWithinAt_Iio (-M)).eq_deriv _ h1 h2
    exact ⟨by rw [riemannR_apply, hdt0, hdx0]; ring, by rw [riemannS_apply, hdt0, hdx0]; ring⟩

/-- When `u` vanishes for `|y| ≥ M` (`M > 0`), `riemannLpEnergy` equals the interval integral on
`[-M, M]`. -/
lemma riemannLpEnergy_eq_intervalIntegral {c : ℝ → ℝ} {lam T' M p t : ℝ} {u : ℝ → ℝ → ℝ}
    (hp : 0 < p) (hT' : 0 < T') (hM : 0 < M)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∀ s ∈ Icc 0 T', ∀ z : ℝ, M ≤ |z| → u s z = 0)
    (ht : t ∈ Icc 0 T') :
    riemannLpEnergy c u p t =
      ∫ x in (-M)..M, (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) := by
  have hvan : ∀ x : ℝ, x ∉ Ioc (-M) M →
      |riemannR c u t x| ^ p + |riemannS c u t x| ^ p = 0 := by
    intro x hx
    have hge : M ≤ |x| := by
      by_cases h1 : x ≤ -M
      · exact le_abs.mpr (Or.inr (by linarith))
      · push Not at h1
        have h2 : M < x := by by_contra hle; push Not at hle; exact hx ⟨h1, hle⟩
        exact le_abs.mpr (Or.inl h2.le)
    obtain ⟨hR0, hS0⟩ := riemann_vanish_of_abs_ge hsol hsupp hT' ht hge
    rw [hR0, hS0, abs_zero, Real.zero_rpow hp.ne', add_zero]
  rw [riemannLpEnergy_def, intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc]
  congr 1 with x
  by_cases hx : x ∈ Ioc (-M) M
  · simp [hx]
  · rw [Set.indicator_of_notMem hx, hvan x hx]

/-- **Lemma 2.2 (, eq. (2.12)) on `[0, T']`**: closed-interval version for
`t ∈ [0, T']`. -/
theorem riemannLpEnergy_le_exp_on_Icc {c : ℝ → ℝ} {lam T' t M_R M_c : ℝ} {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (hsupp : ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Icc 0 T', ∀ x : ℝ, M ≤ |x| → u s x = 0)
    (ht : t ∈ Icc 0 T')
    (hMR : 0 ≤ M_R) (hMc : 0 ≤ M_c)
    (hcpos : ∀ s ∈ Icc 0 t, ∀ x : ℝ, 0 < c (u s x))
    (hR_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |riemannR c u s x| ≤ M_R)
    (hc_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |deriv c (u s x) / c (u s x)| ≤ M_c) :
    riemannLpEnergy c u (2 / lam) t ≤
      riemannLpEnergy c u (2 / lam) 0 *
        Real.exp ((2 / lam) * (2 - lam) * M_R * M_c * t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hsub : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hsol_t : IsClassicalWaveSol c lam (Icc 0 t) u := hsol.mono hsub
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
  let M : ℝ := M₀ + 1
  have hMpos : 0 < M := by linarith
  have hM : ∀ s ∈ Icc 0 t, ∀ x : ℝ, M ≤ |x| → u s x = 0 := fun s hs x hx ↦
    hM₀ s (hsub hs) x (by linarith)
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  let E : ℝ → ℝ := fun s ↦
    ∫ x in (-M)..M, (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))
  let E' : ℝ → ℝ := fun s ↦
    ∫ x in (-M)..M,
      dt (fun r y ↦ |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x
  have hF_cont := (continuousOn_abs_rpow_sum_swap hp hsol_t).mono
    (prod_mono_left (subset_univ (Icc (-M) M)))
  have hFt_cont := (continuousOn_dt_abs_rpow_sum_swap hp hsol_t).mono
    (prod_mono_left (subset_univ (Icc (-M) M)))
  have hFlux_cont := (continuousOn_dx_flux_diff_swap hp hsol_t).mono
    (prod_mono_left (subset_univ (Icc (-M) M)))
  have hderiv_pt : ∀ x ∈ Icc (-M) M, ∀ s ∈ Icc 0 t,
      HasDerivWithinAt
        (fun r ↦ |riemannR c u r x| ^ (2 / lam) + |riemannS c u r x| ^ (2 / lam))
        (dt (fun r y ↦ |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x)
        (Icc 0 t) s := by
    intro x _ s hs
    have hR := hasDerivAt_abs_rpow_riemannR_time hp hsol_t hs x
    have hS := hasDerivAt_abs_rpow_riemannS_time hp hsol_t hs x
    exact (hasDerivAt_add_deriv hR hS).hasDerivWithinAt
  have hE_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt E (E' s) (Icc 0 t) s := by
    intro s hs
    have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      hF_cont hFt_cont hderiv_pt hs
      (Eventually.of_forall fun _ ↦ left_mem_Icc.mpr (by linarith))
      (Eventually.of_forall fun _ ↦ right_mem_Icc.mpr (by linarith))
      (hasDerivWithinAt_const s (Icc 0 t) (-M)) (hasDerivWithinAt_const s (Icc 0 t) M)
    simpa only [mul_zero, sub_zero, zero_add] using hleib
  let Cstar : ℝ := (2 / lam) * (2 - lam) * M_R * M_c
  have hCstar : 0 ≤ Cstar := by
    have : 0 ≤ 2 - lam := by linarith
    positivity
  have hE_ineq : ∀ s ∈ Icc 0 t, E' s ≤ Cstar * E s := by
    intro s hs
    let flux : ℝ → ℝ := fun x ↦
      c (u s x) * (|riemannR c u s x| ^ (2 / lam) - |riemannS c u s x| ^ (2 / lam))
    let rhs : ℝ → ℝ := fun x ↦
      (2 / lam) * (1 / 2 - lam / 4) * (deriv c (u s x) / c (u s x)) *
        riemannR c u s x * riemannS c u s x * (riemannR c u s x - riemannS c u s x) *
        (|riemannR c u s x| ^ (2 / lam - 2) - |riemannS c u s x| ^ (2 / lam - 2))
    have hflux_deriv : ∀ x ∈ uIcc (-M) M, HasDerivAt flux (dx (fun r y ↦
        c (u r y) * (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x) x := by
      intro x _
      have hR := hasDerivAt_flux_riemannR_space hp hsol_t hs x
      have hS := hasDerivAt_flux_riemannS_space hp hsol_t hs x
      have hfun :
          flux = fun y ↦
            c (u s y) * |riemannR c u s y| ^ (2 / lam) -
              c (u s y) * |riemannS c u s y| ^ (2 / lam) := by
        ext y; dsimp [flux]; ring
      change HasDerivAt flux (deriv flux x) x
      rw [hfun]
      exact hasDerivAt_sub_deriv hR hS
    have hflux_int : IntervalIntegrable (fun x ↦ dx (fun r y ↦
        c (u r y) * (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x)
        volume (-M) M :=
      (intervalIntegral.continuousOn_slice_left hFlux_cont hs).intervalIntegrable_of_Icc
        (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hflux_int
    obtain ⟨hRM, hSM⟩ := riemann_vanish_of_abs_ge hsol_t hM ht_pos hs (y := M)
      (by rw [abs_of_pos hMpos])
    obtain ⟨hRmM, hSmM⟩ := riemann_vanish_of_abs_ge hsol_t hM ht_pos hs (y := -M)
      (by rw [abs_neg, abs_of_pos hMpos])
    have hflux0 : flux M - flux (-M) = 0 := by
      simp only [flux, hRM, hSM, hRmM, hSmM, abs_zero, Real.zero_rpow hp0.ne']
      ring
    have hdt_int : IntervalIntegrable (fun x ↦ dt (fun r y ↦
        |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x)
        volume (-M) M :=
      (intervalIntegral.continuousOn_slice_left hFt_cont hs).intervalIntegrable_of_Icc (by linarith)
    have hrhs_int : IntervalIntegrable rhs volume (-M) M := by
      refine (hdt_int.sub hflux_int).congr fun x _ ↦ ?_
      have hcons := flux_sum_conservation hlam0 hlam1 hsol_t hs (hcpos s hs x).ne'
      dsimp only [rhs]
      calc dt (fun r y ↦ |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x -
              dx (fun r y ↦
                c (u r y) * (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x
          = ((2 / lam) * (1 / (2 / lam))) *
              (dt (fun r y ↦ |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x -
                dx (fun r y ↦
                  c (u r y) *
                    (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x) := by
            rw [mul_one_div_cancel hp0.ne', one_mul]
        _ = _ := by rw [mul_assoc, hcons]; ring
    have hE'_eq : E' s = ∫ x in (-M)..M, rhs x := by
      have hsum :
          E' s =
            (∫ x in (-M)..M,
              dx (fun r y ↦
                c (u r y) *
                  (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x) +
              ∫ x in (-M)..M, rhs x := by
        rw [← intervalIntegral.integral_add hflux_int hrhs_int]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have hcons := flux_sum_conservation hlam0 hlam1 hsol_t hs (hcpos s hs x).ne'
        dsimp only [rhs]
        have hpne : (2 / lam) ≠ 0 := hp0.ne'
        calc dt (fun r y ↦ |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x
            = dx (fun r y ↦
                c (u r y) * (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x +
              ((2 / lam) * (1 / (2 / lam))) *
                (dt (fun r y ↦
                    |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x -
                  dx (fun r y ↦
                    c (u r y) *
                      (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x) := by
              rw [mul_one_div_cancel hpne]; ring
          _ = _ := by rw [mul_assoc, hcons]; ring
      rw [hsum, hftc, hflux0, zero_add]
    rw [hE'_eq]
    have hrhs_le : ∀ x ∈ Icc (-M) M,
        rhs x ≤ Cstar * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)) := by
      intro x _
      dsimp [rhs, Cstar]
      have h1 :
          (2 / lam) * (1 / 2 - lam / 4) * (deriv c (u s x) / c (u s x)) *
              riemannR c u s x * riemannS c u s x * (riemannR c u s x - riemannS c u s x) *
              (|riemannR c u s x| ^ (2 / lam - 2) - |riemannS c u s x| ^ (2 / lam - 2)) ≤
            |(2 / lam) * (1 / 2 - lam / 4) * (deriv c (u s x) / c (u s x)) *
              (riemannR c u s x * riemannS c u s x * (riemannR c u s x - riemannS c u s x) *
                (|riemannR c u s x| ^ (2 / lam - 2) - |riemannS c u s x| ^ (2 / lam - 2)))| := by
        convert le_abs_self _ using 2; ring
      have h2 : 0 ≤ (2 / lam) * (1 / 2 - lam / 4) := by
        have : 0 ≤ 1 / 2 - lam / 4 := by linarith
        positivity
      have h3 := abs_mul_mul_sub_abs_rpow_sub_le (riemannR c u s x) (riemannS c u s x) hp
      have hsum0 : 0 ≤ |riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam) :=
        add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
      have hstep :
          |deriv c (u s x) / c (u s x)| *
              |riemannR c u s x * riemannS c u s x * (riemannR c u s x - riemannS c u s x) *
                (|riemannR c u s x| ^ (2 / lam - 2) - |riemannS c u s x| ^ (2 / lam - 2))| ≤
            M_c *
              (4 * M_R * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))) := by
        refine mul_le_mul (hc_bdd s hs x) (h3.trans ?_) (abs_nonneg _) hMc
        gcongr
        exact hR_bdd s hs x
      have h4 :
          |(2 / lam) * (1 / 2 - lam / 4) * (deriv c (u s x) / c (u s x)) *
              (riemannR c u s x * riemannS c u s x * (riemannR c u s x - riemannS c u s x) *
                (|riemannR c u s x| ^ (2 / lam - 2) - |riemannS c u s x| ^ (2 / lam - 2)))| ≤
            (2 / lam) * (1 / 2 - lam / 4) * M_c *
              (4 * M_R * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))) := by
        rw [abs_mul, abs_mul, abs_of_nonneg h2, mul_assoc ((2 / lam) * (1 / 2 - lam / 4)),
          mul_assoc ((2 / lam) * (1 / 2 - lam / 4))]
        exact mul_le_mul_of_nonneg_left hstep h2
      have h5 :
          (2 / lam) * (1 / 2 - lam / 4) * M_c *
              (4 * M_R * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))) =
            (2 / lam) * (2 - lam) * M_R * M_c *
              (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)) := by
        ring
      exact h1.trans (h4.trans_eq h5)
    have hE_int : IntervalIntegrable (fun x ↦
        Cstar * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))) volume (-M) M :=
      ((intervalIntegral.continuousOn_slice_left hF_cont hs).intervalIntegrable_of_Icc
        (by linarith)).const_mul Cstar
    calc ∫ x in (-M)..M, rhs x
        ≤ ∫ x in (-M)..M,
            Cstar * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)) :=
          intervalIntegral.integral_mono_on (by linarith) hrhs_int hE_int hrhs_le
      _ = Cstar * E s := intervalIntegral.integral_const_mul _ _
  -- Apply integrating factor `s ↦ Real.exp (-Cstar * s) * E s` on `[0, t]`.
  let G : ℝ → ℝ := fun s ↦ Real.exp (-Cstar * s) * E s
  have hG_cont : ContinuousOn G (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (intervalIntegral.continuousOn_integral_of_continuousOn hF_cont
        continuousOn_const continuousOn_const
        (fun _ _ ↦ left_mem_Icc.mpr (by linarith))
        (fun _ _ ↦ right_mem_Icc.mpr (by linarith)))
  have hG_anti : AntitoneOn G (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hG_cont
      (f' := fun s ↦ Real.exp (-Cstar * s) * -Cstar * E s + Real.exp (-Cstar * s) * E' s) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hs_cc := Ioo_subset_Icc_self hs
      have hlin : HasDerivAt (fun r : ℝ ↦ -Cstar * r) (-Cstar) s := by
        simpa using (hasDerivAt_id s).const_mul (-Cstar)
      exact hlin.exp.hasDerivWithinAt.mul ((hE_deriv s hs_cc).mono interior_subset)
    · intro s hs
      rw [interior_Icc] at hs
      have hs_cc := Ioo_subset_Icc_self hs
      have hval :
          Real.exp (-Cstar * s) * -Cstar * E s + Real.exp (-Cstar * s) * E' s =
            Real.exp (-Cstar * s) * (E' s - Cstar * E s) := by ring
      rw [hval]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hE_ineq s hs_cc))
  have hGt := hG_anti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  dsimp [G] at hGt
  simp only [mul_zero, Real.exp_zero, one_mul] at hGt
  have hEt : E t ≤ E 0 * Real.exp (Cstar * t) := by
    have hmul := mul_le_mul_of_nonneg_left hGt (Real.exp_pos (Cstar * t)).le
    have hexp1 : Real.exp (Cstar * t) * (Real.exp (-Cstar * t) * E t) = E t := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    rw [hexp1, mul_comm] at hmul
    exact hmul
  rw [riemannLpEnergy_eq_intervalIntegral hp0 ht_pos hMpos hsol_t hM (right_mem_Icc.mpr ht.1),
    riemannLpEnergy_eq_intervalIntegral hp0 ht_pos hMpos hsol_t hM (left_mem_Icc.mpr ht.1)]
  exact hEt

/-- **Lemma 2.2 (, eq. (2.12))**: for `0 < λ ≤ 1` and a compactly supported
classical solution `u` on `[0, T)` with `c(u) > 0`, `|R| ≤ M_R`, and `|c'(u) / c(u)| ≤ M_c` on
`[0, t] × ℝ`,
$$\|R(t)\|_{L^{2/\lambda}}^{2/\lambda} + \|S(t)\|_{L^{2/\lambda}}^{2/\lambda} \le
  \left(\|R(0)\|_{L^{2/\lambda}}^{2/\lambda} + \|S(0)\|_{L^{2/\lambda}}^{2/\lambda}\right)
  e^{C^* t}, \qquad C^* = \frac{2}{\lambda}(2 - \lambda) M_R M_c.$$ -/
theorem riemannLpEnergy_le_exp {c : ℝ → ℝ} {lam T t M_R M_c : ℝ} {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (hsupp : HasCompactSpatialSupportOn u (Ico 0 T))
    (ht : t ∈ Ico 0 T)
    (hMR : 0 ≤ M_R) (hMc : 0 ≤ M_c)
    (hcpos : ∀ s ∈ Icc 0 t, ∀ x : ℝ, 0 < c (u s x))
    (hR_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |riemannR c u s x| ≤ M_R)
    (hc_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |deriv c (u s x) / c (u s x)| ≤ M_c) :
    riemannLpEnergy c u (2 / lam) t ≤
      riemannLpEnergy c u (2 / lam) 0 *
        Real.exp ((2 / lam) * (2 - lam) * M_R * M_c * t) :=
  riemannLpEnergy_le_exp_on_Icc hlam0 hlam1 (hsol.mono (Icc_subset_Ico_right ht.2)) (hsupp t ht)
    (right_mem_Icc.mpr ht.1) hMR hMc hcpos hR_bdd hc_bdd

end SpatialEnergy

/-! ### 3. Characteristic triangle `△_ε` integral identity (eq. (3.8)) -/

section CharacteristicTriangle

/-- **Characteristic triangle integral identity (eq. (3.8), ) on `[0, T']`**:
closed-interval version for `t ∈ [0, T']`. -/
theorem charTriangle_lp_identity_on_Icc {c : ℝ → ℝ} {lam T' t : ℝ} {u : ℝ → ℝ → ℝ}
    {xPlus xMinus tPlus tMinus : ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (ht : t ∈ Icc 0 T')
    (hcpos : ∀ s ∈ Icc 0 t, ∀ y : ℝ, 0 < c (u s y))
    (hxPlus : IsPlusChar c u 0 t xPlus)
    (hxMinus : IsMinusChar c u 0 t xMinus)
    (hmeet : xPlus t = xMinus t)
    (hx_order : ∀ s ∈ Icc 0 t, xPlus 0 ≤ xPlus s ∧ xPlus s ≤ xMinus s ∧ xMinus s ≤ xMinus 0)
    (htPlus_cont : ContinuousOn tPlus (Icc (xPlus 0) (xPlus t)))
    (htPlus_mem : ∀ y ∈ Icc (xPlus 0) (xPlus t), tPlus y ∈ Icc 0 t)
    (htPlus_inv : ∀ s ∈ Icc 0 t, tPlus (xPlus s) = s)
    (htMinus_cont : ContinuousOn tMinus (Icc (xMinus t) (xMinus 0)))
    (htMinus_mem : ∀ y ∈ Icc (xMinus t) (xMinus 0), tMinus y ∈ Icc 0 t)
    (htMinus_inv : ∀ s ∈ Icc 0 t, tMinus (xMinus s) = s) :
    (∫ y in (xPlus 0)..(xPlus t), |riemannR c u (tPlus y) y| ^ (2 / lam)) +
        (∫ y in (xMinus t)..(xMinus 0), |riemannS c u (tMinus y) y| ^ (2 / lam)) =
      (1 / 2) * (∫ y in (xPlus 0)..(xMinus 0),
        (|riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))) +
      ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s),
        (1 / lam) * (1 / 2 - lam / 4) * (deriv c (u s y) / c (u s y)) *
          riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
          (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2)) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hmeet]
    simp
  have hsub : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hsol_t : IsClassicalWaveSol c lam (Icc 0 t) u := hsol.mono hsub
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  have hpne : (2 / lam) ≠ 0 := hp0.ne'
  have hx1_le_x2 : xPlus 0 ≤ xMinus 0 :=
    (hx_order 0 (left_mem_Icc.mpr ht.1)).1.trans
      ((hx_order 0 (left_mem_Icc.mpr ht.1)).2.1.trans (hx_order 0 (left_mem_Icc.mpr ht.1)).2.2)
  let A : ℝ := xPlus 0
  let B : ℝ := xMinus 0
  have hF_cont := (continuousOn_abs_rpow_sum_swap hp hsol_t).mono
    (prod_mono_left (subset_univ (Icc A B)))
  have hFt_cont := (continuousOn_dt_abs_rpow_sum_swap hp hsol_t).mono
    (prod_mono_left (subset_univ (Icc A B)))
  have hFlux_cont := (continuousOn_dx_flux_diff_swap hp hsol_t).mono
    (prod_mono_left (subset_univ (Icc A B)))
  have hderiv_pt : ∀ y ∈ Icc A B, ∀ s ∈ Icc 0 t,
      HasDerivWithinAt
        (fun r ↦ |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam))
        (dt (fun r z ↦ |riemannR c u r z| ^ (2 / lam) + |riemannS c u r z| ^ (2 / lam)) s y)
        (Icc 0 t) s := by
    intro y _ s hs
    have hR := hasDerivAt_abs_rpow_riemannR_time hp hsol_t hs y
    have hS := hasDerivAt_abs_rpow_riemannS_time hp hsol_t hs y
    exact (hasDerivAt_add_deriv hR hS).hasDerivWithinAt
  let J : ℝ → ℝ := fun s ↦
    (1 / (2 / lam)) * ∫ y in (xPlus s)..(xMinus s),
      (|riemannR c u s y| ^ (2 / lam) + |riemannS c u s y| ^ (2 / lam))
  let rhs : ℝ → ℝ → ℝ := fun s y ↦
    (1 / 2 - lam / 4) * (deriv c (u s y) / c (u s y)) *
      riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
      (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2))
  let J' : ℝ → ℝ := fun s ↦
    -lam * (c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
      c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam)) +
      ∫ y in (xPlus s)..(xMinus s), rhs s y
  have hJ_deriv : ∀ s ∈ Icc 0 t, HasDerivWithinAt J (J' s) (Icc 0 t) s := by
    intro s hs
    have hleib := intervalIntegral.hasDerivWithinAt_integral_of_continuousOn
      hF_cont hFt_cont hderiv_pt hs
      (eventually_nhdsWithin_of_forall fun r hr ↦
        ⟨(hx_order r hr).1, (hx_order r hr).2.1.trans (hx_order r hr).2.2⟩)
      (eventually_nhdsWithin_of_forall fun r hr ↦
        ⟨(hx_order r hr).1.trans (hx_order r hr).2.1, (hx_order r hr).2.2⟩)
      (hxPlus.hasDerivWithinAt s hs) (hxMinus.hasDerivWithinAt s hs)
    have hscaled := hleib.const_mul (1 / (2 / lam))
    refine hscaled.congr_deriv ?_
    let flux : ℝ → ℝ := fun y ↦
      c (u s y) * (|riemannR c u s y| ^ (2 / lam) - |riemannS c u s y| ^ (2 / lam))
    have hflux_deriv : ∀ y ∈ uIcc (xPlus s) (xMinus s), HasDerivAt flux (dx (fun r z ↦
        c (u r z) * (|riemannR c u r z| ^ (2 / lam) - |riemannS c u r z| ^ (2 / lam))) s y) y := by
      intro y _
      have hR := hasDerivAt_flux_riemannR_space hp hsol_t hs y
      have hS := hasDerivAt_flux_riemannS_space hp hsol_t hs y
      have hflux_eq :
          flux = fun y ↦
            c (u s y) * |riemannR c u s y| ^ (2 / lam) -
              c (u s y) * |riemannS c u s y| ^ (2 / lam) := by ext z; dsimp [flux]; ring
      change HasDerivAt flux (deriv flux y) y
      rw [hflux_eq]
      exact hasDerivAt_sub_deriv hR hS
    have hdt_int : IntervalIntegrable (fun y ↦ dt (fun r z ↦
        |riemannR c u r z| ^ (2 / lam) + |riemannS c u r z| ^ (2 / lam)) s y)
        volume (xPlus s) (xMinus s) := by
      refine ((intervalIntegral.continuousOn_slice_left hFt_cont hs).mono
        ?_).intervalIntegrable_of_Icc (hx_order s hs).2.1
      exact fun y hy ↦ ⟨(hx_order s hs).1.trans hy.1, hy.2.trans (hx_order s hs).2.2⟩
    have hflux_int : IntervalIntegrable (fun y ↦ dx (fun r z ↦
        c (u r z) * (|riemannR c u r z| ^ (2 / lam) - |riemannS c u r z| ^ (2 / lam))) s y)
        volume (xPlus s) (xMinus s) := by
      refine ((intervalIntegral.continuousOn_slice_left hFlux_cont hs).mono
        ?_).intervalIntegrable_of_Icc (hx_order s hs).2.1
      exact fun y hy ↦ ⟨(hx_order s hs).1.trans hy.1, hy.2.trans (hx_order s hs).2.2⟩
    have hrhs_int : IntervalIntegrable (rhs s) volume (xPlus s) (xMinus s) := by
      refine ((hdt_int.sub hflux_int).const_mul (1 / (2 / lam))).congr fun y _ ↦ ?_
      exact flux_sum_conservation hlam0 hlam1 hsol_t hs (hcpos s hs y).ne'
    have hsplit_int :
        (1 / (2 / lam)) * ∫ y in (xPlus s)..(xMinus s),
            dt (fun r z ↦ |riemannR c u r z| ^ (2 / lam) + |riemannS c u r z| ^ (2 / lam)) s y =
          (1 / (2 / lam)) * (flux (xMinus s) - flux (xPlus s)) +
            ∫ y in (xPlus s)..(xMinus s), rhs s y := by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hflux_int]
      have hadd := intervalIntegral.integral_add (hflux_int.const_mul (1 / (2 / lam))) hrhs_int
      rw [intervalIntegral.integral_const_mul] at hadd
      rw [← hadd, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hcons := flux_sum_conservation hlam0 hlam1 hsol_t hs (hcpos s hs y).ne'
      dsimp [rhs] at hcons ⊢
      linarith
    simp only [J']
    rw [mul_add, hsplit_int]
    field_simp [hpne, hlam0.ne']
    ring
  have hbnd1_cont : ContinuousOn (fun s ↦
      c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
        c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam)) (Icc 0 t) := by
    have hcu_p : ContinuousOn (fun s ↦ c (u s (xPlus s))) (Icc 0 t) :=
      (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxPlus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    have hcu_m : ContinuousOn (fun s ↦ c (u s (xMinus s))) (Icc 0 t) :=
      (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    have hR_p : ContinuousOn (fun s ↦ riemannR c u s (xPlus s)) (Icc 0 t) :=
      (continuousOn_riemannR_of_sol hsol_t).comp (continuousOn_id.prodMk hxPlus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    have hS_m : ContinuousOn (fun s ↦ riemannS c u s (xMinus s)) (Icc 0 t) :=
      (continuousOn_riemannS_of_sol hsol_t).comp (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    exact (hcu_p.mul (hR_p.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)).add
      (hcu_m.mul (hS_m.norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
  have hrhs_s_cont : ContinuousOn (fun s ↦ ∫ y in (xPlus s)..(xMinus s), rhs s y) (Icc 0 t) := by
    have h2d : ContinuousOn (uncurry fun y s ↦ rhs s y) (Icc A B ×ˢ Icc 0 t) := by
      have hswap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
      have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) (Icc A B ×ˢ Icc 0 t) (Icc 0 t ×ˢ univ) :=
        fun q hq ↦ ⟨hq.2, mem_univ _⟩
      have hc1 := (continuousOn_deriv_c_comp hsol_t).comp hswap.continuousOn hmaps
      have hcu := hsol_t.continuousOn_c_comp.comp hswap.continuousOn hmaps
      have hRc := (continuousOn_riemannR_of_sol hsol_t).comp hswap.continuousOn hmaps
      have hSc := (continuousOn_riemannS_of_sol hsol_t).comp hswap.continuousOn hmaps
      have hp2 : 0 ≤ 2 / lam - 2 := by linarith
      exact (((((continuousOn_const.mul (hc1.div hcu fun q hq ↦ (hcpos q.2 hq.2 q.1).ne')).mul
        hRc).mul hSc).mul (hRc.sub hSc)).mul
        ((hRc.norm.rpow_const fun _ _ ↦ Or.inr hp2).sub
          (hSc.norm.rpow_const fun _ _ ↦ Or.inr hp2)))
    exact intervalIntegral.continuousOn_integral_of_continuousOn h2d
      hxPlus.continuousOn hxMinus.continuousOn
      (fun r hr ↦ ⟨(hx_order r hr).1, (hx_order r hr).2.1.trans (hx_order r hr).2.2⟩)
      (fun r hr ↦ ⟨(hx_order r hr).1.trans (hx_order r hr).2.1, (hx_order r hr).2.2⟩)
  have hJ'_cont : ContinuousOn J' (Icc 0 t) :=
    (continuousOn_const.mul hbnd1_cont).add hrhs_s_cont
  have hJ'_int : IntervalIntegrable J' volume 0 t :=
    hJ'_cont.intervalIntegrable_of_Icc ht.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs ↦ (hJ_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hJ_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    hJ'_int
  have hJt : J t = 0 := by dsimp [J]; rw [hmeet, intervalIntegral.integral_same, mul_zero]
  -- Change of variables along `xPlus` and `xMinus` via `HasDerivWithinAt` on `[0, t]`.
  have hcov_plus :
      (∫ y in (xPlus 0)..(xPlus t), |riemannR c u (tPlus y) y| ^ (2 / lam)) =
        ∫ s in (0 : ℝ)..t, |riemannR c u s (xPlus s)| ^ (2 / lam) * c (u s (xPlus s)) := by
    have hxPlus_le : xPlus 0 ≤ xPlus t := (hx_order t (right_mem_Icc.mpr ht.1)).1
    have hmono : MonotoneOn xPlus (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hxPlus.continuousOn
        (fun r hr ↦ (hxPlus.hasDerivWithinAt r (interior_subset hr)).mono interior_subset)
        (fun r hr ↦ (hcpos r (interior_subset hr) (xPlus r)).le)
    have hmaps : MapsTo xPlus (Icc 0 t) (Icc (xPlus 0) (xPlus t)) :=
      fun s hs ↦ ⟨hmono (left_mem_Icc.mpr ht.1) hs hs.1,
        hmono hs (right_mem_Icc.mpr ht.1) hs.2⟩
    let f : ℝ → ℝ := fun y ↦ |riemannR c u (tPlus y) y| ^ (2 / lam)
    have hf_cont : ContinuousOn f (Icc (xPlus 0) (xPlus t)) :=
      ((continuousOn_riemannR_of_sol hsol_t).comp (htPlus_cont.prodMk continuousOn_id)
        fun y hy ↦ ⟨htPlus_mem y hy, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
    let F : ℝ → ℝ := fun s ↦ ∫ y in (xPlus 0)..(xPlus s), f y
    have hF_deriv : ∀ s ∈ Icc 0 t,
        HasDerivWithinAt F (|riemannR c u s (xPlus s)| ^ (2 / lam) * c (u s (xPlus s)))
          (Icc 0 t) s := by
      intro s hs
      have hG := intervalIntegral.hasDerivWithinAt_integral_upper_smul_of_continuousOn
        (F := fun y _ ↦ f y) (Ft := fun _ _ ↦ (0 : ℝ))
        (hf_cont.comp continuousOn_fst fun q hq ↦ hq.1) continuousOn_const
        (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _)
        (left_mem_Icc.mpr hxPlus_le) hs
        (eventually_nhdsWithin_of_forall fun r hr ↦ hmaps hr)
        (hxPlus.hasDerivWithinAt s hs)
      simpa only [F, f, htPlus_inv s hs, smul_eq_mul, mul_comm (c (u s (xPlus s))),
        intervalIntegral.integral_zero, add_zero] using hG
    have hG_int : IntervalIntegrable (fun s ↦
        |riemannR c u s (xPlus s)| ^ (2 / lam) * c (u s (xPlus s))) volume 0 t := by
      have h1 := ((continuousOn_riemannR_of_sol hsol_t).comp
        (continuousOn_id.prodMk hxPlus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩).norm.rpow_const (p := 2 / lam) fun _ _ ↦ Or.inr hp0.le
      have h2 := (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxPlus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
      exact (h1.mul h2).intervalIntegrable_of_Icc ht.1
    have hftc_p := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ (hF_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hF_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      hG_int
    dsimp [F, f] at hftc_p
    rw [intervalIntegral.integral_same, sub_zero] at hftc_p
    exact hftc_p.symm
  have hcov_minus :
      (∫ y in (xMinus t)..(xMinus 0), |riemannS c u (tMinus y) y| ^ (2 / lam)) =
        ∫ s in (0 : ℝ)..t, |riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s)) := by
    have hxMinus_le : xMinus t ≤ xMinus 0 := (hx_order t (right_mem_Icc.mpr ht.1)).2.2
    have hanti : AntitoneOn xMinus (Icc 0 t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hxMinus.continuousOn
        (fun r hr ↦ (hxMinus.hasDerivWithinAt r (interior_subset hr)).mono interior_subset)
        (fun r hr ↦ neg_nonpos.mpr (hcpos r (interior_subset hr) (xMinus r)).le)
    have hmaps : MapsTo xMinus (Icc 0 t) (Icc (xMinus t) (xMinus 0)) :=
      fun s hs ↦ ⟨hanti hs (right_mem_Icc.mpr ht.1) hs.2,
        hanti (left_mem_Icc.mpr ht.1) hs hs.1⟩
    let f : ℝ → ℝ := fun y ↦ |riemannS c u (tMinus y) y| ^ (2 / lam)
    have hf_cont : ContinuousOn f (Icc (xMinus t) (xMinus 0)) :=
      ((continuousOn_riemannS_of_sol hsol_t).comp (htMinus_cont.prodMk continuousOn_id)
        fun y hy ↦ ⟨htMinus_mem y hy, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le
    let F : ℝ → ℝ := fun s ↦ ∫ y in (xMinus s)..(xMinus 0), f y
    have hF_deriv : ∀ s ∈ Icc 0 t,
        HasDerivWithinAt F (|riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s)))
          (Icc 0 t) s := by
      intro s hs
      have hG := intervalIntegral.hasDerivWithinAt_integral_lower_smul_of_continuousOn
        (F := fun y _ ↦ f y) (Ft := fun _ _ ↦ (0 : ℝ))
        (hf_cont.comp continuousOn_fst fun q hq ↦ hq.1) continuousOn_const
        (fun _ _ _ _ ↦ hasDerivWithinAt_const _ _ _)
        (right_mem_Icc.mpr hxMinus_le) hs
        (eventually_nhdsWithin_of_forall fun r hr ↦ hmaps hr)
        (hxMinus.hasDerivWithinAt s hs)
      simpa only [F, f, htMinus_inv s hs, smul_eq_mul, neg_mul, neg_neg,
        mul_comm (c (u s (xMinus s))), intervalIntegral.integral_zero, add_zero] using hG
    have hG_int : IntervalIntegrable (fun s ↦
        |riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s))) volume 0 t := by
      have h1 := ((continuousOn_riemannS_of_sol hsol_t).comp
        (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩).norm.rpow_const (p := 2 / lam) fun _ _ ↦ Or.inr hp0.le
      have h2 := (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
      exact (h1.mul h2).intervalIntegrable_of_Icc ht.1
    have hftc_m := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun s hs ↦ (hF_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hF_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
      hG_int
    dsimp [F, f] at hftc_m
    rw [intervalIntegral.integral_same, sub_zero] at hftc_m
    exact hftc_m.symm
  have hbnd1_cont : ContinuousOn (fun s ↦
      c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
        c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam)) (Icc 0 t) := by
    have hcu_p : ContinuousOn (fun s ↦ c (u s (xPlus s))) (Icc 0 t) :=
      (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxPlus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    have hcu_m : ContinuousOn (fun s ↦ c (u s (xMinus s))) (Icc 0 t) :=
      (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    have hR_p : ContinuousOn (fun s ↦ riemannR c u s (xPlus s)) (Icc 0 t) :=
      (continuousOn_riemannR_of_sol hsol_t).comp (continuousOn_id.prodMk hxPlus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    have hS_m : ContinuousOn (fun s ↦ riemannS c u s (xMinus s)) (Icc 0 t) :=
      (continuousOn_riemannS_of_sol hsol_t).comp (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    exact (hcu_p.mul (hR_p.norm.rpow_const fun _ _ ↦ Or.inr hp0.le)).add
      (hcu_m.mul (hS_m.norm.rpow_const fun _ _ ↦ Or.inr hp0.le))
  have hrhs_s_cont : ContinuousOn (fun s ↦ ∫ y in (xPlus s)..(xMinus s), rhs s y) (Icc 0 t) := by
    have h2d : ContinuousOn (uncurry fun y s ↦ rhs s y) (Icc A B ×ˢ Icc 0 t) := by
      have hswap : Continuous (fun q : ℝ × ℝ ↦ (q.2, q.1)) := continuous_snd.prodMk continuous_fst
      have hmaps : MapsTo (fun q : ℝ × ℝ ↦ (q.2, q.1)) (Icc A B ×ˢ Icc 0 t) (Icc 0 t ×ˢ univ) :=
        fun q hq ↦ ⟨hq.2, mem_univ _⟩
      have hc1 := (continuousOn_deriv_c_comp hsol_t).comp hswap.continuousOn hmaps
      have hcu := hsol_t.continuousOn_c_comp.comp hswap.continuousOn hmaps
      have hRc := (continuousOn_riemannR_of_sol hsol_t).comp hswap.continuousOn hmaps
      have hSc := (continuousOn_riemannS_of_sol hsol_t).comp hswap.continuousOn hmaps
      have hp2 : 0 ≤ 2 / lam - 2 := by linarith
      exact (((((continuousOn_const.mul (hc1.div hcu fun q hq ↦ (hcpos q.2 hq.2 q.1).ne')).mul
        hRc).mul hSc).mul (hRc.sub hSc)).mul
        ((hRc.norm.rpow_const fun _ _ ↦ Or.inr hp2).sub
          (hSc.norm.rpow_const fun _ _ ↦ Or.inr hp2)))
    exact intervalIntegral.continuousOn_integral_of_continuousOn h2d
      hxPlus.continuousOn hxMinus.continuousOn
      (fun r hr ↦ ⟨(hx_order r hr).1, (hx_order r hr).2.1.trans (hx_order r hr).2.2⟩)
      (fun r hr ↦ ⟨(hx_order r hr).1.trans (hx_order r hr).2.1, (hx_order r hr).2.2⟩)
  have hJ'_split :
      (∫ s in (0 : ℝ)..t, J' s) =
        -lam * (∫ s in (0 : ℝ)..t,
          (c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
            c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam))) +
        ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y := by
    have h1 := (hbnd1_cont.intervalIntegrable_of_Icc (μ := volume) ht.1).const_mul (-lam)
    have h2 := hrhs_s_cont.intervalIntegrable_of_Icc (μ := volume) ht.1
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
  have hcov_sum :
      (∫ y in (xPlus 0)..(xPlus t), |riemannR c u (tPlus y) y| ^ (2 / lam)) +
        (∫ y in (xMinus t)..(xMinus 0), |riemannS c u (tMinus y) y| ^ (2 / lam)) =
      ∫ s in (0 : ℝ)..t,
        (c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
          c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam)) := by
    have h1 : ContinuousOn (fun s ↦ |riemannR c u s (xPlus s)| ^ (2 / lam)) (Icc 0 t) :=
      (((continuousOn_riemannR_of_sol hsol_t).comp (continuousOn_id.prodMk hxPlus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
    have h2 : ContinuousOn (fun s ↦ c (u s (xPlus s))) (Icc 0 t) :=
      (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxPlus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    have h3 : ContinuousOn (fun s ↦ |riemannS c u s (xMinus s)| ^ (2 / lam)) (Icc 0 t) :=
      (((continuousOn_riemannS_of_sol hsol_t).comp (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩).norm.rpow_const fun _ _ ↦ Or.inr hp0.le)
    have h4 : ContinuousOn (fun s ↦ c (u s (xMinus s))) (Icc 0 t) :=
      (hsol_t.continuousOn_c_comp).comp (continuousOn_id.prodMk hxMinus.continuousOn)
        fun r hr ↦ ⟨hr, mem_univ _⟩
    have h12 : ContinuousOn (fun s ↦ |riemannR c u s (xPlus s)| ^ (2 / lam) * c (u s (xPlus s)))
        (Icc 0 t) := h1.mul h2
    have h34 : ContinuousOn (fun s ↦ |riemannS c u s (xMinus s)| ^ (2 / lam) * c (u s (xMinus s)))
        (Icc 0 t) := h3.mul h4
    rw [hcov_plus, hcov_minus, ← intervalIntegral.integral_add
      (h12.intervalIntegrable_of_Icc ht.1)
      (h34.intervalIntegrable_of_Icc ht.1)]
    congr 1 with s; ring
  have hrhs_scale :
      (∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s),
        (1 / lam) * (1 / 2 - lam / 4) * (deriv c (u s y) / c (u s y)) *
          riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
          (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2))) =
      (1 / lam) * ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with s
    rw [← intervalIntegral.integral_const_mul]
    congr 1 with y
    dsimp [rhs]; ring
  rw [hcov_sum, hrhs_scale]
  have hmain_eq : J 0 =
      lam * (∫ s in (0 : ℝ)..t,
        (c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
          c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam))) -
      ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y := by
    have hJ'_neg : -∫ s in (0 : ℝ)..t, J' s =
        lam * (∫ s in (0 : ℝ)..t,
          (c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
            c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam))) -
        ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y := by
      rw [hJ'_split]; ring
    rw [hftc, hJt, zero_sub, neg_neg] at hJ'_neg
    exact hJ'_neg
  change (1 / (2 / lam)) * (∫ y in (xPlus 0)..(xMinus 0),
        (|riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))) = _ at hmain_eq
  have hlam_ne : lam ≠ 0 := hlam0.ne'
  have hlam_eq :
      lam * (∫ s in (0 : ℝ)..t,
          (c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
            c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam))) =
        (1 / (2 / lam)) * (∫ y in (xPlus 0)..(xMinus 0),
          (|riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))) +
        ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y := by
    linarith
  have halg (X Y : ℝ) : (1 / lam) * ((1 / (2 / lam)) * X + Y) = (1 / 2) * X + (1 / lam) * Y := by
    field_simp [hlam_ne]
  calc ∫ s in (0 : ℝ)..t,
        (c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
          c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam))
      = (1 / lam) * (lam * (∫ s in (0 : ℝ)..t,
          (c (u s (xPlus s)) * |riemannR c u s (xPlus s)| ^ (2 / lam) +
            c (u s (xMinus s)) * |riemannS c u s (xMinus s)| ^ (2 / lam)))) := by
        field_simp [hlam_ne]
    _ = (1 / lam) * ((1 / (2 / lam)) * (∫ y in (xPlus 0)..(xMinus 0),
          (|riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))) +
          ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y) := by
        rw [hlam_eq]
    _ = (1 / 2) * (∫ y in (xPlus 0)..(xMinus 0),
          (|riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))) +
        (1 / lam) * ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s), rhs s y :=
        halg _ _

/-- **Characteristic triangle integral identity (eq. (3.8), )**: for `0 < λ ≤ 1`,
a classical solution `u` on `[0, T)` with `c(u) > 0`, and backward characteristics `x_±(s)` on
`[0, t]` (`t ∈ [0, T)`) with spatial inverses `t_+(y)` on `[x_+(0), x_+(t)]` and `t_-(y)` on
`[x_-(t), x_-(0)]` meeting at `x_+(t) = x_-(t)`. -/
theorem charTriangle_lp_identity {c : ℝ → ℝ} {lam T t : ℝ} {u : ℝ → ℝ → ℝ}
    {xPlus xMinus tPlus tMinus : ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (ht : t ∈ Ico 0 T)
    (hcpos : ∀ s ∈ Icc 0 t, ∀ y : ℝ, 0 < c (u s y))
    (hxPlus : IsPlusChar c u 0 t xPlus)
    (hxMinus : IsMinusChar c u 0 t xMinus)
    (hmeet : xPlus t = xMinus t)
    (hx_order : ∀ s ∈ Icc 0 t, xPlus 0 ≤ xPlus s ∧ xPlus s ≤ xMinus s ∧ xMinus s ≤ xMinus 0)
    (htPlus_cont : ContinuousOn tPlus (Icc (xPlus 0) (xPlus t)))
    (htPlus_mem : ∀ y ∈ Icc (xPlus 0) (xPlus t), tPlus y ∈ Icc 0 t)
    (htPlus_inv : ∀ s ∈ Icc 0 t, tPlus (xPlus s) = s)
    (htMinus_cont : ContinuousOn tMinus (Icc (xMinus t) (xMinus 0)))
    (htMinus_mem : ∀ y ∈ Icc (xMinus t) (xMinus 0), tMinus y ∈ Icc 0 t)
    (htMinus_inv : ∀ s ∈ Icc 0 t, tMinus (xMinus s) = s) :
    (∫ y in (xPlus 0)..(xPlus t), |riemannR c u (tPlus y) y| ^ (2 / lam)) +
        (∫ y in (xMinus t)..(xMinus 0), |riemannS c u (tMinus y) y| ^ (2 / lam)) =
      (1 / 2) * (∫ y in (xPlus 0)..(xMinus 0),
        (|riemannR c u 0 y| ^ (2 / lam) + |riemannS c u 0 y| ^ (2 / lam))) +
      ∫ s in (0 : ℝ)..t, ∫ y in (xPlus s)..(xMinus s),
        (1 / lam) * (1 / 2 - lam / 4) * (deriv c (u s y) / c (u s y)) *
          riemannR c u s y * riemannS c u s y * (riemannR c u s y - riemannS c u s y) *
          (|riemannR c u s y| ^ (2 / lam - 2) - |riemannS c u s y| ^ (2 / lam - 2)) :=
  charTriangle_lp_identity_on_Icc hlam0 hlam1 (hsol.mono (Icc_subset_Ico_right ht.2))
    (right_mem_Icc.mpr ht.1) hcpos hxPlus hxMinus hmeet hx_order htPlus_cont htPlus_mem htPlus_inv
    htMinus_cont htMinus_mem htMinus_inv

end CharacteristicTriangle

end Papers.arxiv_2203_04807
