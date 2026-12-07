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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2203_04807.Basic

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Papers.arxiv_2203_04807.LpIdentity
import Papers.arxiv_2203_04807.LpContinuity
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# $L^{2/\lambda}$ Energy Estimates, Conservation Identities, and Characteristic Triangle Bounds

This module proves the pointwise flux-divergence identities for $|R|^p$ and $|S|^p$
($p = 2/\lambda$), the exponential $L^{2/\lambda}$ energy bound of Lemma 2.2,
and the characteristic triangle $\triangle_\varepsilon$ integral identity and estimate
(Section 3.1, eq. (3.8)) for classical solutions to the 1D quasilinear wave equation
$$u_{tt} = c(u)^2 u_{xx} + \lambda c(u) c'(u) (u_x)^2.$$

## Main declarations

* `Papers.arxiv_2203_04807.dt_abs_rpow_riemannR_sub_dx_flux`,
  `Papers.arxiv_2203_04807.dt_abs_rpow_riemannS_add_dx_flux`: pointwise flux-divergence
  identities (eqs. (2.11) and (2.12)) for $|R|^p$ and $|S|^p$ when $p \ge 2$.
* `Papers.arxiv_2203_04807.flux_sum_conservation`,
  `Papers.arxiv_2203_04807.flux_diff_conservation`: summed and subtracted conservation-type
  identities (eqs. (2.13) and (4.1)) for $p = 2 / \lambda$ ($0 < \lambda \le 1$).
* `Papers.arxiv_2203_04807.riemannLpEnergy`,
  `Papers.arxiv_2203_04807.riemannLpEnergy_le_exp`: spatial $L^{2/\lambda}$ energy functional
  $\int_{\mathbb{R}} (|R(t, x)|^{2/\lambda} + |S(t, x)|^{2/\lambda})\,dx$ and the Grönwall-type
  bound of Lemma 2.2.
* `Papers.arxiv_2203_04807.charTriangle_lp_identity`: exact flux identity on a characteristic
  triangle $\triangle_\varepsilon$ (eq. (3.8)).

## Source correspondence

- Eqs. (2.11)–(2.13):
  `dt_abs_rpow_riemannR_sub_dx_flux`, `dt_abs_rpow_riemannS_add_dx_flux`, `flux_sum_conservation`.
- Lemma 2.2 (eq. (2.8)): `riemannLpEnergy`, `riemannLpEnergy_le_exp`.
- Eq. (3.8): `charTriangle_lp_identity`.
- Eq. (4.1): `flux_diff_conservation`.

## Formalization Notes

- In Section 4.1 (line 674 of `main.tex`), eq. (4.1) prints an extraneous integral sign
  $\int_{\mathbb{R}}$ on the right-hand side of the differential identity before integrating over
  $[t_1, t_2] \times (-\infty, x]$; `flux_diff_conservation` formalizes the pointwise identity
  obtained by subtracting eq. (2.11) from eq. (2.12).
-/

public section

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

/-- Pointwise flux-divergence identity for `|R|^p` (eq. (2.11)) when `p ≥ 2` and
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

/-- Pointwise flux-divergence identity for `|S|^p` (eq. (2.12)) when `p ≥ 2` and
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

/-- Summed conservation-type identity (eq. (2.13)) for `p = 2 / λ` (`0 < λ ≤ 1`). -/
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

/-- Subtracted conservation-type identity (eq. (4.1)) for `p = 2 / λ` (`0 < λ ≤ 1`). -/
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
  have hc' := continuousOn_deriv_c_comp hsol
  have hdtR : ContinuousOn (fun q : ℝ × ℝ ↦ dt (riemannR c u) q.2 q.1) (univ ×ˢ Icc 0 T') :=
    (continuousOn_dt_riemannR_of_sol hsol hc').comp hswap.continuousOn hmaps
  have hdtS : ContinuousOn (fun q : ℝ × ℝ ↦ dt (riemannS c u) q.2 q.1) (univ ×ˢ Icc 0 T') :=
    (continuousOn_dt_riemannS_of_sol hsol hc').comp hswap.continuousOn hmaps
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
  have hc'0 := continuousOn_deriv_c_comp hsol
  have hdxR := (continuousOn_dx_riemannR_of_sol hsol hc'0).comp hswap.continuousOn hmaps
  have hdxS := (continuousOn_dx_riemannS_of_sol hsol hc'0).comp hswap.continuousOn hmaps
  have hdxu := (continuousOn_uncurry_dx_of_contDiffAt hsol.contDiffAt_u).comp
    hswap.continuousOn hmaps
  have hc' := hc'0.comp hswap.continuousOn hmaps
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
    riemannLpEnergy c u p t = ∫ x : ℝ, (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p) := by rfl

/-- `riemannLpEnergy` is always nonnegative. -/
theorem riemannLpEnergy_nonneg (c : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (p t : ℝ) :
    0 ≤ riemannLpEnergy c u p t :=
  integral_nonneg fun _ ↦
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Pointwise domination bound for `riemannLpEnergy`. -/
theorem riemannLpEnergy_le_integral_of_le {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p t : ℝ} {g : ℝ → ℝ}
    (hg : Integrable g volume)
    (hle : ∀ x : ℝ, |riemannR c u t x| ^ p + |riemannS c u t x| ^ p ≤ g x) :
    riemannLpEnergy c u p t ≤ ∫ x : ℝ, g x :=
  integral_mono_of_nonneg
    (Eventually.of_forall fun _ ↦
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    hg (Eventually.of_forall hle)

/-- Any interval integral of `|R|^p + |S|^p` (`a ≤ b`) is bounded above by `riemannLpEnergy`. -/
theorem intervalIntegral_rpow_sum_le_riemannLpEnergy {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p t a b : ℝ}
    (hab : a ≤ b)
    (hint : Integrable (fun y : ℝ ↦ |riemannR c u t y| ^ p + |riemannS c u t y| ^ p) volume) :
    (∫ y in a..b, (|riemannR c u t y| ^ p + |riemannS c u t y| ^ p)) ≤
      riemannLpEnergy c u p t := by
  dsimp only [riemannLpEnergy]
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_le_integral hint
    (Eventually.of_forall fun _ ↦
      add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Integral comparison against a constant multiple of `riemannLpEnergy`. -/
theorem integral_le_mul_riemannLpEnergy {c : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {p t C : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f volume)
    (hint : Integrable (fun x : ℝ ↦ |riemannR c u t x| ^ p + |riemannS c u t x| ^ p) volume)
    (hpt : ∀ x : ℝ, f x ≤ C * (|riemannR c u t x| ^ p + |riemannS c u t x| ^ p)) :
    (∫ x : ℝ, f x) ≤ C * riemannLpEnergy c u p t := by
  dsimp only [riemannLpEnergy]
  rw [← integral_const_mul]
  exact integral_mono hf (hint.const_mul _) hpt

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
        have h1 : HasDerivWithinAt (fun z ↦ u t z) (dx u t y) (Ioi y) y := by
          rw [dx_apply]
          exact hdiff.hasDerivAt.hasDerivWithinAt
        have h2 : HasDerivWithinAt (fun z ↦ u t z) 0 (Ioi y) y :=
          (hasDerivWithinAt_const y (Ioi y) (0 : ℝ)).congr_of_eventuallyEq hev (hsupp t ht y hy)
        exact (uniqueDiffWithinAt_Ioi y).eq_deriv _ h1 h2
      · have hev : (fun z ↦ u t z) =ᶠ[𝓝[<] (-M)] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with z hz
          have hzlt : z < -M := hz
          exact hsupp t ht z (le_abs.mpr (Or.inr (by linarith)))
        have h1 : HasDerivWithinAt (fun z ↦ u t z) (dx u t (-M)) (Iio (-M)) (-M) := by
          rw [dx_apply]
          exact hdiff.hasDerivAt.hasDerivWithinAt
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
  dsimp only [riemannLpEnergy]
  rw [intervalIntegral.integral_of_le (by linarith),
    ← integral_indicator measurableSet_Ioc]
  congr 1 with x
  by_cases hx : x ∈ Ioc (-M) M
  · simp [hx]
  · rw [Set.indicator_of_notMem hx, hvan x hx]

private lemma riemannLpEnergy_interval_bound_on_Icc {c : ℝ → ℝ} {lam t M_R M_c M : ℝ}
    {u : ℝ → ℝ → ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol_t : IsClassicalWaveSol c lam (Icc 0 t) u) (ht_pos : 0 < t) (hMpos : 0 < M)
    (hMR : 0 ≤ M_R) (hMc : 0 ≤ M_c)
    (hcpos : ∀ s ∈ Icc 0 t, ∀ x : ℝ, 0 < c (u s x))
    (hR_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |riemannR c u s x| ≤ M_R)
    (hc_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |deriv c (u s x) / c (u s x)| ≤ M_c) :
    (∫ x in (-M)..M, (|riemannR c u t x| ^ (2 / lam) + |riemannS c u t x| ^ (2 / lam))) ≤
      (∫ x in (-M)..M, (|riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam))) *
        Real.exp ((2 / lam) * (2 - lam) * M_R * M_c * t) +
      Real.exp ((2 / lam) * (2 - lam) * M_R * M_c * t) *
        ∫ s in (0 : ℝ)..t, Real.exp (-((2 / lam) * (2 - lam) * M_R * M_c) * s) *
          (c (u s M) * (|riemannR c u s M| ^ (2 / lam) - |riemannS c u s M| ^ (2 / lam)) -
            c (u s (-M)) *
              (|riemannR c u s (-M)| ^ (2 / lam) - |riemannS c u s (-M)| ^ (2 / lam))) := by
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  let E : ℝ → ℝ := fun s ↦
    ∫ x in (-M)..M, (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))
  let E' : ℝ → ℝ := fun s ↦
    ∫ x in (-M)..M,
      dt (fun r y ↦ |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x
  let bdry : ℝ → ℝ := fun s ↦
    c (u s M) * (|riemannR c u s M| ^ (2 / lam) - |riemannS c u s M| ^ (2 / lam)) -
      c (u s (-M)) * (|riemannR c u s (-M)| ^ (2 / lam) - |riemannS c u s (-M)| ^ (2 / lam))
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
    rw [dt_apply]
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
    have h2lam : 0 ≤ 2 - lam := by linarith
    dsimp [Cstar]; positivity
  have hE_ineq : ∀ s ∈ Icc 0 t, E' s ≤ Cstar * E s + bdry s := by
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
      have hfun : flux = fun y ↦
          c (u s y) * |riemannR c u s y| ^ (2 / lam) -
            c (u s y) * |riemannS c u s y| ^ (2 / lam) := by ext y; dsimp [flux]; ring
      rw [dx_apply]
      change HasDerivAt flux (deriv flux x) x
      rw [hfun]
      exact hasDerivAt_sub_deriv (hasDerivAt_flux_riemannR_space hp hsol_t hs x)
        (hasDerivAt_flux_riemannS_space hp hsol_t hs x)
    have hflux_int : IntervalIntegrable (fun x ↦ dx (fun r y ↦
        c (u r y) * (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x)
        volume (-M) M :=
      (intervalIntegral.continuousOn_slice_left hFlux_cont hs).intervalIntegrable_of_Icc
        (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hflux_int
    have hdt_int : IntervalIntegrable (fun x ↦ dt (fun r y ↦
        |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x)
        volume (-M) M :=
      (intervalIntegral.continuousOn_slice_left hFt_cont hs).intervalIntegrable_of_Icc (by linarith)
    have hpt_id : ∀ x : ℝ, dt (fun r y ↦
          |riemannR c u r y| ^ (2 / lam) + |riemannS c u r y| ^ (2 / lam)) s x =
        dx (fun r y ↦
          c (u r y) * (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x +
        rhs x := fun x ↦ by
      have hcons := congrArg ((2 / lam) * ·)
        (flux_sum_conservation hlam0 hlam1 hsol_t hs (hcpos s hs x).ne')
      dsimp only [rhs]
      field_simp [hlam0.ne'] at hcons ⊢
      linarith
    have hrhs_int : IntervalIntegrable rhs volume (-M) M :=
      (hdt_int.sub hflux_int).congr fun x _ ↦ by rw [hpt_id x]; ring
    have hE'_eq : E' s = bdry s + ∫ x in (-M)..M, rhs x := by
      have hsum : E' s = (∫ x in (-M)..M, dx (fun r y ↦ c (u r y) *
          (|riemannR c u r y| ^ (2 / lam) - |riemannS c u r y| ^ (2 / lam))) s x) +
          ∫ x in (-M)..M, rhs x := by
        rw [← intervalIntegral.integral_add hflux_int hrhs_int]
        exact intervalIntegral.integral_congr fun x _ ↦ hpt_id x
      rw [hsum, hftc]
    have hrhs_le : ∀ x ∈ Icc (-M) M,
        rhs x ≤ Cstar * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)) := by
      intro x _
      have h2 : 0 ≤ (2 / lam) * (1 / 2 - lam / 4) := by
        have : 0 ≤ 1 / 2 - lam / 4 := by linarith
        positivity
      have h3 := abs_mul_mul_sub_abs_rpow_sub_le (riemannR c u s x) (riemannS c u s x) hp
      have hstep : |deriv c (u s x) / c (u s x)| *
          |riemannR c u s x * riemannS c u s x * (riemannR c u s x - riemannS c u s x) *
            (|riemannR c u s x| ^ (2 / lam - 2) - |riemannS c u s x| ^ (2 / lam - 2))| ≤
          M_c * (4 * M_R * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))) :=
        mul_le_mul (hc_bdd s hs x) (h3.trans (by gcongr; exact hR_bdd s hs x)) (abs_nonneg _) hMc
      have h4 : |rhs x| ≤ (2 / lam) * (1 / 2 - lam / 4) *
          (|deriv c (u s x) / c (u s x)| *
            |riemannR c u s x * riemannS c u s x * (riemannR c u s x - riemannS c u s x) *
              (|riemannR c u s x| ^ (2 / lam - 2) - |riemannS c u s x| ^ (2 / lam - 2))|) := by
        have heq : rhs x = ((2 / lam) * (1 / 2 - lam / 4)) * ((deriv c (u s x) / c (u s x)) *
            (riemannR c u s x * riemannS c u s x * (riemannR c u s x - riemannS c u s x) *
              (|riemannR c u s x| ^ (2 / lam - 2) - |riemannS c u s x| ^ (2 / lam - 2)))) := by
          dsimp [rhs]; ring
        rw [heq, abs_mul, abs_of_nonneg h2, abs_mul]
      calc rhs x ≤ |rhs x| := le_abs_self _
        _ ≤ _ := h4
        _ ≤ (2 / lam) * (1 / 2 - lam / 4) *
              (M_c * (4 * M_R *
                (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)))) :=
            mul_le_mul_of_nonneg_left hstep h2
        _ = Cstar * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)) := by
            dsimp [Cstar]; ring
    have hE_int : IntervalIntegrable (fun x ↦
        Cstar * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam))) volume (-M) M :=
      ((intervalIntegral.continuousOn_slice_left hF_cont hs).intervalIntegrable_of_Icc
        (by linarith)).const_mul Cstar
    rw [hE'_eq, add_comm (bdry s)]
    gcongr
    calc ∫ x in (-M)..M, rhs x
        ≤ ∫ x in (-M)..M,
            Cstar * (|riemannR c u s x| ^ (2 / lam) + |riemannS c u s x| ^ (2 / lam)) :=
          intervalIntegral.integral_mono_on (by linarith) hrhs_int hE_int hrhs_le
      _ = Cstar * E s := intervalIntegral.integral_const_mul _ _
  have hfluxAt_cont : ∀ y : ℝ, ContinuousOn (fun s ↦
      c (u s y) * (|riemannR c u s y| ^ (2 / lam) - |riemannS c u s y| ^ (2 / lam)))
      (Icc 0 t) := fun y ↦ by
    have hpair : ContinuousOn (fun s : ℝ ↦ (s, y)) (Icc 0 t) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hcu := hsol_t.continuousOn_c_comp.comp hpair (fun s hs ↦ ⟨hs, trivial⟩)
    have hR := (continuousOn_riemannR_of_sol hsol_t).comp hpair (fun s hs ↦ ⟨hs, trivial⟩)
    have hS := (continuousOn_riemannS_of_sol hsol_t).comp hpair (fun s hs ↦ ⟨hs, trivial⟩)
    exact hcu.mul ((hR.abs.rpow_const fun _ _ ↦ Or.inr hp0.le).sub
      (hS.abs.rpow_const fun _ _ ↦ Or.inr hp0.le))
  have hB_cont : ContinuousOn (fun s ↦ Real.exp (-Cstar * s) * bdry s) (Icc 0 t) :=
    (Continuous.continuousOn (by fun_prop)).mul ((hfluxAt_cont M).sub (hfluxAt_cont (-M)))
  let H : ℝ → ℝ := fun s ↦
    Real.exp (-Cstar * s) * E s - ∫ r in (0 : ℝ)..s, Real.exp (-Cstar * r) * bdry r
  have hE_cont : ContinuousOn E (Icc 0 t) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hF_cont
      continuousOn_const continuousOn_const
      (fun _ _ ↦ left_mem_Icc.mpr (by linarith)) (fun _ _ ↦ right_mem_Icc.mpr (by linarith))
  have hH_cont : ContinuousOn H (Icc 0 t) := by
    have hprim : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, Real.exp (-Cstar * r) * bdry r)
        (Icc 0 t) := by
      rw [← uIcc_of_le ht_pos.le]
      exact intervalIntegral.continuousOn_primitive_interval
        (uIcc_of_le ht_pos.le ▸ hB_cont.integrableOn_Icc)
    exact ((Continuous.continuousOn (by fun_prop)).mul hE_cont).sub hprim
  have hH_anti : AntitoneOn H (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hH_cont
      (f' := fun s ↦ Real.exp (-Cstar * s) * -Cstar * E s + Real.exp (-Cstar * s) * E' s -
        Real.exp (-Cstar * s) * bdry s) ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      have hlin : HasDerivAt (fun r : ℝ ↦ -Cstar * r) (-Cstar) s := by
        simpa using (hasDerivAt_id s).const_mul (-Cstar)
      have hG := hlin.exp.hasDerivWithinAt.mul ((hE_deriv s (Ioo_subset_Icc_self hs)).mono
        interior_subset)
      have hP : HasDerivWithinAt (fun r ↦ ∫ y in (0 : ℝ)..r, Real.exp (-Cstar * y) * bdry y)
          (Real.exp (-Cstar * s) * bdry s) (interior (Icc 0 t)) s := by
        rw [interior_Icc]
        refine (intervalIntegral.integral_hasDerivAt_right
          ((hB_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
          ((hB_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
          (hB_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))).hasDerivWithinAt
      exact hG.sub hP
    · intro s hs
      rw [interior_Icc] at hs
      have hval : Real.exp (-Cstar * s) * -Cstar * E s + Real.exp (-Cstar * s) * E' s -
            Real.exp (-Cstar * s) * bdry s =
          Real.exp (-Cstar * s) * (E' s - (Cstar * E s + bdry s)) := by ring
      rw [hval]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hE_ineq s (Ioo_subset_Icc_self hs)))
  have hHt := hH_anti (left_mem_Icc.mpr ht_pos.le) (right_mem_Icc.mpr ht_pos.le) ht_pos.le
  dsimp [H] at hHt
  simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero] at hHt
  have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hHt) (Real.exp_pos (Cstar * t)).le
  have hexp1 : Real.exp (Cstar * t) * (Real.exp (-Cstar * t) * E t) = E t := by
    rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  rw [hexp1, mul_add, mul_comm (Real.exp (Cstar * t)) (E 0), add_comm] at hmul
  exact hmul

private lemma riemannLpEnergy_integrable_and_le_exp_on_Icc
    {c : ℝ → ℝ} {lam T' t M_R M_c : ℝ} {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (ht : t ∈ Icc 0 T')
    (hMR : 0 ≤ M_R) (hMc : 0 ≤ M_c)
    (hcpos : ∀ s ∈ Icc 0 t, ∀ x : ℝ, 0 < c (u s x))
    (hR_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |riemannR c u s x| ≤ M_R)
    (hc_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |deriv c (u s x) / c (u s x)| ≤ M_c)
    (hinit_int : Integrable (fun x : ℝ ↦
      |riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam)) volume)
    (hflux : ∀ ε > 0, ∃ M₀ : ℝ, ∀ s ∈ Icc 0 t, ∀ x : ℝ, M₀ ≤ |x| →
      |c (u s x) * (|riemannR c u s x| ^ (2 / lam) - |riemannS c u s x| ^ (2 / lam))| ≤ ε) :
    Integrable (fun x : ℝ ↦
      |riemannR c u t x| ^ (2 / lam) + |riemannS c u t x| ^ (2 / lam)) volume ∧
    riemannLpEnergy c u (2 / lam) t ≤
      riemannLpEnergy c u (2 / lam) 0 *
        Real.exp ((2 / lam) * (2 - lam) * M_R * M_c * t) := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · exact ⟨hinit_int, by simp⟩
  have hsub : Icc 0 t ⊆ Icc 0 T' := Icc_subset_Icc_right ht.2
  have hsol_t : IsClassicalWaveSol c lam (Icc 0 t) u := hsol.mono hsub
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  let Cstar : ℝ := (2 / lam) * (2 - lam) * M_R * M_c
  have hCstar : 0 ≤ Cstar := by
    have h2lam : 0 ≤ 2 - lam := by linarith
    dsimp [Cstar]; positivity
  let f : ℝ → ℝ := fun x ↦ |riemannR c u t x| ^ (2 / lam) + |riemannS c u t x| ^ (2 / lam)
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := fun x ↦
    add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hf_cont : Continuous f := by
    have hpair : Continuous (fun x : ℝ ↦ (x, t)) := continuous_id.prodMk continuous_const
    have hcont_t := (continuousOn_abs_rpow_sum_swap hp hsol_t).comp
      (hpair.continuousOn : ContinuousOn (fun x : ℝ ↦ (x, t)) univ)
      (fun x _ ↦ ⟨trivial, right_mem_Icc.mpr ht_pos.le⟩)
    exact continuousOn_univ.mp hcont_t
  let B : ℝ := riemannLpEnergy c u (2 / lam) 0 * Real.exp (Cstar * t)
  have hinterval_le : ∀ M₀ : ℝ, 0 < M₀ → ∫ x in (-M₀)..M₀, f x ≤ B := by
    intro M₀ hM₀
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / (2 * (t + 1) * Real.exp (Cstar * t))
    have hδ : 0 < δ := by positivity
    obtain ⟨M₁, hM₁⟩ := hflux δ hδ
    let M : ℝ := max M₀ (max M₁ 1)
    have hM_ge_M0 : M₀ ≤ M := le_max_left _ _
    have hM_ge_M1 : M₁ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hM_pos : 0 < M := lt_of_lt_of_le hM₀ hM_ge_M0
    have hbound := riemannLpEnergy_interval_bound_on_Icc hlam0 hlam1 hsol_t ht_pos hM_pos
      hMR hMc hcpos hR_bdd hc_bdd
    have hE0_le : (∫ x in (-M)..M,
        (|riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam))) ≤
        riemannLpEnergy c u (2 / lam) 0 :=
      intervalIntegral_rpow_sum_le_riemannLpEnergy (by linarith) hinit_int
    have hbdry_le : ∀ s ∈ Icc 0 t,
        Real.exp (-Cstar * s) *
          (c (u s M) * (|riemannR c u s M| ^ (2 / lam) - |riemannS c u s M| ^ (2 / lam)) -
            c (u s (-M)) *
              (|riemannR c u s (-M)| ^ (2 / lam) - |riemannS c u s (-M)| ^ (2 / lam))) ≤
          2 * δ := fun s hs ↦ by
      have h1 := hM₁ s hs M (by rw [abs_of_pos hM_pos]; exact hM_ge_M1)
      have h2 := hM₁ s hs (-M) (by rw [abs_neg, abs_of_pos hM_pos]; exact hM_ge_M1)
      have hexp_le : Real.exp (-Cstar * s) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hCstar) hs.1)
      have hdiff_le : |c (u s M) * (|riemannR c u s M| ^ (2 / lam) -
            |riemannS c u s M| ^ (2 / lam)) -
          c (u s (-M)) * (|riemannR c u s (-M)| ^ (2 / lam) -
            |riemannS c u s (-M)| ^ (2 / lam))| ≤ 2 * δ := (abs_sub _ _).trans (by linarith)
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul hexp_le hdiff_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hint_bdry_le : (∫ s in (0 : ℝ)..t, Real.exp (-Cstar * s) *
        (c (u s M) * (|riemannR c u s M| ^ (2 / lam) - |riemannS c u s M| ^ (2 / lam)) -
          c (u s (-M)) *
            (|riemannR c u s (-M)| ^ (2 / lam) - |riemannS c u s (-M)| ^ (2 / lam)))) ≤
        2 * δ * t := by
      have hci : ContinuousOn (fun s ↦ Real.exp (-Cstar * s) *
          (c (u s M) * (|riemannR c u s M| ^ (2 / lam) - |riemannS c u s M| ^ (2 / lam)) -
            c (u s (-M)) *
              (|riemannR c u s (-M)| ^ (2 / lam) - |riemannS c u s (-M)| ^ (2 / lam))))
          (Icc 0 t) := by
        have hp_nn : 0 ≤ 2 / lam := by linarith
        have hfluxAt : ∀ y : ℝ, ContinuousOn (fun s ↦
            c (u s y) * (|riemannR c u s y| ^ (2 / lam) - |riemannS c u s y| ^ (2 / lam)))
            (Icc 0 t) := fun y ↦ by
          have hpair : ContinuousOn (fun s : ℝ ↦ (s, y)) (Icc 0 t) :=
            (continuous_id.prodMk continuous_const).continuousOn
          exact (hsol_t.continuousOn_c_comp.comp hpair (fun s hs ↦ ⟨hs, trivial⟩)).mul
            ((((continuousOn_riemannR_of_sol hsol_t).comp hpair
              (fun s hs ↦ ⟨hs, trivial⟩)).abs.rpow_const fun _ _ ↦ Or.inr hp_nn).sub
              (((continuousOn_riemannS_of_sol hsol_t).comp hpair
                (fun s hs ↦ ⟨hs, trivial⟩)).abs.rpow_const fun _ _ ↦ Or.inr hp_nn))
        exact (Continuous.continuousOn (by fun_prop)).mul ((hfluxAt M).sub (hfluxAt (-M)))
      calc ∫ s in (0 : ℝ)..t, _
          ≤ ∫ _ in (0 : ℝ)..t, 2 * δ :=
            intervalIntegral.integral_mono_on ht_pos.le (hci.intervalIntegrable_of_Icc ht_pos.le)
              intervalIntegrable_const hbdry_le
        _ = 2 * δ * t := by simp [smul_eq_mul]; ring
    have hM0_le_M : ∫ x in (-M₀)..M₀, f x ≤ ∫ x in (-M)..M, f x := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set
        (hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (ae_of_all _ hf_nonneg) (Eventually.of_forall (Ioc_subset_Ioc (by linarith) hM_ge_M0))
    have hrem : Real.exp (Cstar * t) * (2 * δ * t) ≤ ε := by
      have hratio : t / (t + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      calc Real.exp (Cstar * t) * (2 * δ * t)
          = ε * (t / (t + 1)) := by dsimp [δ]; field_simp
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hratio hε.le
        _ = ε := mul_one ε
    calc ∫ x in (-M₀)..M₀, f x
        ≤ ∫ x in (-M)..M, f x := hM0_le_M
      _ ≤ riemannLpEnergy c u (2 / lam) 0 * Real.exp (Cstar * t) +
          Real.exp (Cstar * t) * (2 * δ * t) :=
          hbound.trans (add_le_add
            (mul_le_mul_of_nonneg_right hE0_le (Real.exp_pos _).le)
            (mul_le_mul_of_nonneg_left hint_bdry_le (Real.exp_pos _).le))
      _ ≤ B + ε := add_le_add_right hrem B
  have hbot : Tendsto (fun n : ℕ ↦ -((n : ℝ) + 1)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hf_int : Integrable f volume := by
    refine integrable_of_intervalIntegral_norm_bounded (l := atTop)
      (a := fun n : ℕ ↦ -((n : ℝ) + 1)) (b := fun n : ℕ ↦ (n : ℝ) + 1) B
      (fun n ↦ hf_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      hbot htop (Eventually.of_forall fun n ↦ ?_)
    have h1 : ∀ x, ‖f x‖ = f x := fun x ↦ Real.norm_of_nonneg (hf_nonneg x)
    simp_rw [h1]
    exact hinterval_le ((n : ℝ) + 1) (by positivity)
  have htend : Tendsto (fun n : ℕ ↦ ∫ x in (-((n : ℝ) + 1))..((n : ℝ) + 1), f x) atTop
      (𝓝 (∫ x : ℝ, f x)) :=
    intervalIntegral_tendsto_integral hf_int hbot htop
  refine ⟨hf_int, ?_⟩
  exact le_of_tendsto htend
    (Eventually.of_forall fun n ↦ hinterval_le ((n : ℝ) + 1) (by positivity))

/-- **Integrability in Lemma 2.2**: under initial $L^{2/\lambda}$ integrability and uniformly
vanishing boundary flux on `[0, t]`, `|R(t, ·)|^{2/\lambda} + |S(t, ·)|^{2/\lambda}` is
integrable on `ℝ`. -/
theorem integrable_rpow_sum_of_vanishing_flux {c : ℝ → ℝ} {lam T t M_R M_c : ℝ} {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (ht : t ∈ Ico 0 T)
    (hMR : 0 ≤ M_R) (hMc : 0 ≤ M_c)
    (hcpos : ∀ s ∈ Icc 0 t, ∀ x : ℝ, 0 < c (u s x))
    (hR_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |riemannR c u s x| ≤ M_R)
    (hc_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |deriv c (u s x) / c (u s x)| ≤ M_c)
    (hinit_int : Integrable (fun x : ℝ ↦
      |riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam)) volume)
    (hflux : ∀ ε > 0, ∃ M₀ : ℝ, ∀ s ∈ Icc 0 t, ∀ x : ℝ, M₀ ≤ |x| →
      |c (u s x) * (|riemannR c u s x| ^ (2 / lam) - |riemannS c u s x| ^ (2 / lam))| ≤ ε) :
    Integrable (fun x : ℝ ↦
      |riemannR c u t x| ^ (2 / lam) + |riemannS c u t x| ^ (2 / lam)) volume :=
  (riemannLpEnergy_integrable_and_le_exp_on_Icc hlam0 hlam1
    (hsol.mono (Icc_subset_Ico_right ht.2)) (right_mem_Icc.mpr ht.1)
    hMR hMc hcpos hR_bdd hc_bdd hinit_int hflux).1

/-- **Lemma 2.2 (eq. (2.8)) on `[0, T']`**: closed-interval version for `t ∈ [0, T']`
under initial $L^{2/\lambda}$ integrability and uniformly vanishing boundary flux. -/
theorem riemannLpEnergy_le_exp_on_Icc {c : ℝ → ℝ} {lam T' t M_R M_c : ℝ} {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Icc 0 T') u)
    (ht : t ∈ Icc 0 T')
    (hMR : 0 ≤ M_R) (hMc : 0 ≤ M_c)
    (hcpos : ∀ s ∈ Icc 0 t, ∀ x : ℝ, 0 < c (u s x))
    (hR_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |riemannR c u s x| ≤ M_R)
    (hc_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |deriv c (u s x) / c (u s x)| ≤ M_c)
    (hinit_int : Integrable (fun x : ℝ ↦
      |riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam)) volume)
    (hflux : ∀ ε > 0, ∃ M₀ : ℝ, ∀ s ∈ Icc 0 t, ∀ x : ℝ, M₀ ≤ |x| →
      |c (u s x) * (|riemannR c u s x| ^ (2 / lam) - |riemannS c u s x| ^ (2 / lam))| ≤ ε) :
    riemannLpEnergy c u (2 / lam) t ≤
      riemannLpEnergy c u (2 / lam) 0 *
        Real.exp ((2 / lam) * (2 - lam) * M_R * M_c * t) :=
  (riemannLpEnergy_integrable_and_le_exp_on_Icc hlam0 hlam1 hsol ht
    hMR hMc hcpos hR_bdd hc_bdd hinit_int hflux).2

/-- Compact-support specialization of `riemannLpEnergy_le_exp_on_Icc`. -/
theorem riemannLpEnergy_le_exp_on_Icc_of_compactSupport
    {c : ℝ → ℝ} {lam T' t M_R M_c : ℝ} {u : ℝ → ℝ → ℝ}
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
  have hT' : 0 < T' := lt_of_lt_of_le ht_pos ht.2
  have hp : 2 ≤ 2 / lam := two_le_two_div hlam0 hlam1
  have hp0 : 0 < 2 / lam := by linarith
  obtain ⟨M₀, hM₀pos, hM₀⟩ := hsupp
  have hinit_int : Integrable (fun x : ℝ ↦
      |riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam)) volume := by
    let f : ℝ → ℝ := fun x ↦ |riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam)
    have hpair : ContinuousOn (fun x : ℝ ↦ (x, (0 : ℝ))) (Icc (-M₀) M₀) :=
      (continuous_id.prodMk continuous_const).continuousOn
    have hf_cont : ContinuousOn f (Icc (-M₀) M₀) :=
      (continuousOn_abs_rpow_sum_swap hp hsol).comp hpair
        (fun x _ ↦ ⟨trivial, left_mem_Icc.mpr hT'.le⟩)
    have hf_eq : Set.indicator (Icc (-M₀) M₀) f = f := by
      ext x
      by_cases hx : x ∈ Icc (-M₀) M₀
      · simp [hx]
      · rw [Set.indicator_of_notMem hx]
        have hgt : M₀ < |x| := by
          by_contra hle; push Not at hle
          exact hx (abs_le.mp hle)
        obtain ⟨hR0, hS0⟩ := riemann_vanish_of_abs_gt hsol hM₀ hT' (left_mem_Icc.mpr hT'.le) hgt
        dsimp [f]; rw [hR0, hS0, abs_zero, Real.zero_rpow hp0.ne', add_zero]
    change Integrable f volume
    rw [← hf_eq]
    exact hf_cont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hflux : ∀ ε > 0, ∃ M : ℝ, ∀ s ∈ Icc 0 t, ∀ x : ℝ, M ≤ |x| →
      |c (u s x) * (|riemannR c u s x| ^ (2 / lam) - |riemannS c u s x| ^ (2 / lam))| ≤ ε :=
    fun ε hε ↦ ⟨M₀, fun s hs x hx ↦ by
      obtain ⟨hR0, hS0⟩ := riemann_vanish_of_abs_ge hsol hM₀ hT' (Icc_subset_Icc_right ht.2 hs) hx
      simp [hR0, hS0, Real.zero_rpow hp0.ne', hε.le]⟩
  exact riemannLpEnergy_le_exp_on_Icc hlam0 hlam1 hsol ht hMR hMc hcpos hR_bdd hc_bdd
    hinit_int hflux

/-- **Lemma 2.2 (eq. (2.8))**: for `0 < λ ≤ 1` and a classical solution `u` on `[0, T)` with
`c(u) > 0`, `|R| ≤ M_R`, `|c'(u) / c(u)| ≤ M_c`, initial $L^{2/\lambda}$ integrability, and
uniformly vanishing spatial boundary flux on `[0, t] × ℝ`,
$$\|R(t)\|_{L^{2/\lambda}}^{2/\lambda} + \|S(t)\|_{L^{2/\lambda}}^{2/\lambda} \le
  \left(\|R(0)\|_{L^{2/\lambda}}^{2/\lambda} + \|S(0)\|_{L^{2/\lambda}}^{2/\lambda}\right)
  e^{C^* t}, \qquad C^* = \frac{2}{\lambda}(2 - \lambda) M_R M_c.$$
-/
theorem riemannLpEnergy_le_exp {c : ℝ → ℝ} {lam T t M_R M_c : ℝ} {u : ℝ → ℝ → ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (hsol : IsClassicalWaveSol c lam (Ico 0 T) u)
    (ht : t ∈ Ico 0 T)
    (hMR : 0 ≤ M_R) (hMc : 0 ≤ M_c)
    (hcpos : ∀ s ∈ Icc 0 t, ∀ x : ℝ, 0 < c (u s x))
    (hR_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |riemannR c u s x| ≤ M_R)
    (hc_bdd : ∀ s ∈ Icc 0 t, ∀ x : ℝ, |deriv c (u s x) / c (u s x)| ≤ M_c)
    (hinit_int : Integrable (fun x : ℝ ↦
      |riemannR c u 0 x| ^ (2 / lam) + |riemannS c u 0 x| ^ (2 / lam)) volume)
    (hflux : ∀ ε > 0, ∃ M₀ : ℝ, ∀ s ∈ Icc 0 t, ∀ x : ℝ, M₀ ≤ |x| →
      |c (u s x) * (|riemannR c u s x| ^ (2 / lam) - |riemannS c u s x| ^ (2 / lam))| ≤ ε) :
    riemannLpEnergy c u (2 / lam) t ≤
      riemannLpEnergy c u (2 / lam) 0 *
        Real.exp ((2 / lam) * (2 - lam) * M_R * M_c * t) :=
  riemannLpEnergy_le_exp_on_Icc hlam0 hlam1 (hsol.mono (Icc_subset_Ico_right ht.2))
    (right_mem_Icc.mpr ht.1) hMR hMc hcpos hR_bdd hc_bdd hinit_int hflux

end SpatialEnergy

/-! ### 3. Characteristic triangle `△_ε` integral identity (eq. (3.8)) -/

section CharacteristicTriangle

/-- **Characteristic triangle integral identity (eq. (3.8)) on `[0, T']`**:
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
    rw [dt_apply]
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
      rw [dx_apply]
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

/-- **Characteristic triangle integral identity (eq. (3.8))**: for `0 < λ ≤ 1`,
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
