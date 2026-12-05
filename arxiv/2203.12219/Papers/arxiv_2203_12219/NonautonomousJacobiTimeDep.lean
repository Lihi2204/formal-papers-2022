/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "New nonlocal constants
   and first integrals for nonlinear Jacobi-type equations", arXiv:2203.12219,
   https://arxiv.org/abs/2203.12219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12219.NonautonomousJacobiTimeIndep
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Nonlocal Constants and First Integrals for Non-Autonomous Jacobi Equations (`∂_t φ ≠ 0`)

Formalizes Subsection 3.2 (, Theorem 4 , ,
, Remark 2 ) and Subsection 3.2.1 of
Mattia Scomparin, "New nonlocal constants and first integrals for nonlinear Jacobi-type
equations", `arXiv:2203.12219`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2203_12219.jacobiTimeLogDeriv`,
  `Papers.arxiv_2203_12219.jacobiTimeLogDeriv_eq_partialFst_log`: auxiliary time log-derivative
  `u(t, x) = 2 ∂_t² φ / ∂_t φ + ∂_t φ`.
* `nonautonomousPtNeNonlocalConstant`: nonlocal constant functional for `∂_t φ ≠ 0`.
* `nonautonomousPtNeNonlocalConstant_const`: corrected Theorem 4 establishing invariance of
  `nonautonomousPtNeNonlocalConstant` along
  solutions of the non-autonomous Jacobi equation.
* `Papers.arxiv_2203_12219.nonautonomousPtNe_errata_counterexample`: explicit counterexample
  demonstrating that the printed `\eqref{eq:rr}` condition alone is insufficient without the
  corrected compatibility conditions from `\eqref{eq:klk}`.
* `Papers.arxiv_2203_12219.nonautonomousPtNe_firstIntegral_remark`: Remark 2,
  reducing the nonlocal constant to a local first integral when the integrand is an exact time
  derivative.
* `Papers.arxiv_2203_12219.isAppJacobiSol`,
  `Papers.arxiv_2203_12219.appJacobiFirstIntegralI`,
  `Papers.arxiv_2203_12219.appJacobiFirstIntegralI_const`,
  `Papers.arxiv_2203_12219.appJacobiFirstIntegralJ`,
  `Papers.arxiv_2203_12219.appJacobiFirstIntegralJ_const`,
  `Papers.arxiv_2203_12219.appJacobiExplicitSolution`,
  `appJacobiExplicitSolution_solves`: Subsection 3.2.1 local first integrals `\mathcal{I}`,
  `\mathcal{J}` and explicit general
  solution of `\ddot{x} + \frac{1}{2}\dot{x}^2 + \dot{x} + \varrho e^{-(t+x)/2} = 0`.

## Source correspondence

* `Scomparin_Nonlocal_constants_Painleve.tex` (`arXiv:2203.12219`):
  * : `isNonautonomousJacobiSol` (imported from `NonautonomousJacobiTimeIndep`).
  * : `jacobiTimeLogDeriv`, `jacobiTimeLogDeriv_eq_partialFst_log`.
  * , , :
    `nonautonomousPtNeNonlocalConstant`, `nonautonomousPtNeNonlocalConstant_const`,
    `nonautonomousPtNe_errata_counterexample`.
  * : `nonautonomousPtNe_firstIntegral_remark`.
  * , , , :
    `isAppJacobiSol`, `appJacobiFirstIntegralI`, `appJacobiFirstIntegralI_const`,
    `appJacobiFirstIntegralJ`, `appJacobiFirstIntegralJ_const`, `appJacobiExplicitSolution`,
    `appJacobiExplicitSolution_solves`.

## Formalization Notes

* In Theorem 4 (, `\eqref{eq:rr}`, lines 459–474 of
  `Scomparin_Nonlocal_constants_Painleve.tex`), the proof writes `k_± = ± ρ₁` instead of
  `k_± = a e^φ \bar{B}_± = ± 2 ρ₁ / u` where `u = ∂_t(2 ln ∂_t φ + φ)`, omitting both the
  time-independence requirement `∂_t u = 0` from `∂_t k_± = 0` and the `u`-derivative /
  coefficient terms in `∂_x k_± = ∓(∂_t a ± a b_±) e^φ` (`\eqref{eq:klk}`). See
  `nonautonomousPtNeNonlocalConstant_const` for the corrected statement and
  `nonautonomousPtNe_errata_counterexample` for a counterexample to the printed `\eqref{eq:rr}`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2203_12219

/-! ### 1. Auxiliary Time Log-Derivative -/

/-- Auxiliary time log-derivative `u(t, q) = 2 ∂_t² φ(t, q) / ∂_t φ(t, q) + ∂_t φ(t, q)`,
coinciding with `∂_t(2 ln ∂_t φ + φ)` whenever `∂_t φ > 0` while remaining
untotalized for `∂_t φ < 0`. -/
noncomputable def jacobiTimeLogDeriv (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * partialFst (partialFst φ) p / partialFst φ p + partialFst φ p

/-- Definitional unfolding of `jacobiTimeLogDeriv`. -/
theorem jacobiTimeLogDeriv_def (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    jacobiTimeLogDeriv φ p =
      2 * partialFst (partialFst φ) p / partialFst φ p + partialFst φ p := rfl

/-- When `0 < partialFst φ p` and `φ` is `C²` on an open set `Ω` containing `p`,
`jacobiTimeLogDeriv φ p` equals `∂_t(2 ln ∂_t φ + φ)` at `p`. -/
theorem jacobiTimeLogDeriv_eq_partialFst_log {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) {p : ℝ × ℝ} (hp : p ∈ Ω)
    (hpos : 0 < partialFst φ p) :
    jacobiTimeLogDeriv φ p =
      partialFst (fun q ↦ 2 * Real.log (partialFst φ q) + φ q) p := by
  have hφ_fst : ContDiffOn ℝ 1 (partialFst φ) Ω := hφ.partialFst hΩ
  have hd_fst : DifferentiableAt ℝ (fun t ↦ partialFst φ (t, p.2)) p.1 :=
    hφ_fst.differentiableAt_fst hΩ le_rfl hp
  have hd_φ : DifferentiableAt ℝ (fun t ↦ φ (t, p.2)) p.1 :=
    hφ.differentiableAt_fst hΩ (by norm_num) hp
  have hd_log : DifferentiableAt ℝ (fun t ↦ Real.log (partialFst φ (t, p.2))) p.1 :=
    (Real.differentiableAt_log hpos.ne').comp p.1 hd_fst
  have hd_2log : DifferentiableAt ℝ (fun t ↦ 2 * Real.log (partialFst φ (t, p.2))) p.1 :=
    hd_log.const_mul 2
  have hsmul : (fun q ↦ 2 * Real.log (partialFst φ q)) =
      fun q ↦ (2 : ℝ) • Real.log (partialFst φ q) := rfl
  rw [partialFst_add hd_2log hd_φ, hsmul, partialFst_const_smul,
    partialFst_comp_scalar (Real.differentiableAt_log hpos.ne') hd_fst,
    Real.deriv_log, smul_eq_mul, jacobiTimeLogDeriv_def]
  ring

/-- Nonlocal constant functional for the non-autonomous Jacobi equation
in the case `∂_t φ ≠ 0`. -/
noncomputable def nonautonomousPtNeNonlocalConstant
    (φ : ℝ × ℝ → ℝ) (ρ₁ ρ₂ : ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) : ℝ :=
  (deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / jacobiTimeLogDeriv φ (t, x t)) *
    Real.exp ((1 / 2) * ∫ τ in t₀..t,
      jacobiTimeLogDeriv φ (τ, x τ) * (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2)))

/-- Definitional unfolding of `nonautonomousPtNeNonlocalConstant`. -/
theorem nonautonomousPtNeNonlocalConstant_def
    (φ : ℝ × ℝ → ℝ) (ρ₁ ρ₂ : ℝ → ℝ) (x : ℝ → ℝ) (t₀ t : ℝ) :
    nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x t₀ t =
      (deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / jacobiTimeLogDeriv φ (t, x t)) *
        Real.exp ((1 / 2) * ∫ τ in t₀..t,
          jacobiTimeLogDeriv φ (τ, x τ) *
            (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) := rfl

/-- Evaluation of `nonautonomousPtNeNonlocalConstant` at the anchor time `t₀`. -/
@[simp]
theorem nonautonomousPtNeNonlocalConstant_self
    (φ : ℝ × ℝ → ℝ) (ρ₁ ρ₂ : ℝ → ℝ) (x : ℝ → ℝ) (t₀ : ℝ) :
    nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x t₀ t₀ =
      deriv x t₀ * Real.exp (φ (t₀, x t₀) / 2) +
        2 * ρ₁ (x t₀) / jacobiTimeLogDeriv φ (t₀, x t₀) := by
  simp [nonautonomousPtNeNonlocalConstant_def]

/-! ### 2. Theorem 4 -/

private lemma contDiffOn_jacobiTimeLogDeriv {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ Ω) (hφ_fst : ∀ p ∈ Ω, partialFst φ p ≠ 0) :
    ContDiffOn ℝ 1 (jacobiTimeLogDeriv φ) Ω := by
  have h1 : ContDiffOn ℝ 2 (partialFst φ) Ω := hφ.partialFst hΩ
  have h1' : ContDiffOn ℝ 1 (partialFst φ) Ω := h1.of_le (by norm_num)
  have h2 : ContDiffOn ℝ 1 (partialFst (partialFst φ)) Ω := h1.partialFst hΩ
  exact ((contDiffOn_const.mul h2).div h1' hφ_fst).add h1'

private lemma continuousOn_nonautonomousPtNe_integrand
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {s : Set ℝ}
    {φ : ℝ × ℝ → ℝ} {ρ₁ ρ₂ x : ℝ → ℝ}
    (hx_mem : ∀ t ∈ s, (t, x t) ∈ Ω)
    (hx : ContDiffOn ℝ 2 x s)
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hφ_fst : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hρ₁ : ContDiff ℝ 1 ρ₁) (hρ₂ : ContDiff ℝ 1 ρ₂)
    (hρ₁_ne : ∀ t ∈ s, ρ₁ (x t) ≠ 0) :
    ContinuousOn (fun τ ↦ jacobiTimeLogDeriv φ (τ, x τ) *
      (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) s := by
  have hu_cd : ContDiffOn ℝ 1 (jacobiTimeLogDeriv φ) Ω :=
    contDiffOn_jacobiTimeLogDeriv hΩ hφ hφ_fst
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le (by norm_num)
  have hgraph : ContinuousOn (fun τ ↦ (τ, x τ)) s :=
    continuousOn_id.prodMk hx.continuousOn
  have hu_cont : ContinuousOn (fun τ ↦ jacobiTimeLogDeriv φ (τ, x τ)) s :=
    hu_cd.continuousOn.comp hgraph hx_mem
  have hφ_cont : ContinuousOn (fun τ ↦ φ (τ, x τ)) s :=
    hφ1.continuousOn.comp hgraph hx_mem
  have hρ₁_cont : ContinuousOn (fun τ ↦ ρ₁ (x τ)) s :=
    hρ₁.continuous.comp_continuousOn hx.continuousOn
  have hρ₂_cont : ContinuousOn (fun τ ↦ ρ₂ (x τ)) s :=
    hρ₂.continuous.comp_continuousOn hx.continuousOn
  have hexp_cont : ContinuousOn (fun τ ↦ Real.exp (-φ (τ, x τ) / 2)) s :=
    Real.continuous_exp.comp_continuousOn (hφ_cont.neg.div_const 2)
  exact hu_cont.mul
    (continuousOn_const.add ((hρ₂_cont.div hρ₁_cont hρ₁_ne).mul hexp_cont))

private lemma hasDerivAt_nonautonomousPtNe_prefactor
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {s : Set ℝ} (hs : IsOpen s)
    {φ B : ℝ × ℝ → ℝ} {ρ₁ ρ₂ x : ℝ → ℝ}
    (hx_mem : ∀ t ∈ s, (t, x t) ∈ Ω)
    (hx : ContDiffOn ℝ 2 x s)
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hφ_fst : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hu_ne : ∀ p ∈ Ω, jacobiTimeLogDeriv φ p ≠ 0)
    (hu_fst : ∀ p ∈ Ω, partialFst (jacobiTimeLogDeriv φ) p = 0)
    (hρ₁ : ContDiff ℝ 1 ρ₁)
    (hρ₁_ne : ∀ t ∈ s, ρ₁ (x t) ≠ 0)
    (hB : ∀ p ∈ Ω, B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2)
    (hcompat : ∀ t ∈ s,
      let u := jacobiTimeLogDeriv φ
      2 * deriv ρ₁ (x t) / u (t, x t) -
        2 * ρ₁ (x t) * partialSnd u (t, x t) / u (t, x t) ^ 2 +
        (partialFst (partialFst φ) (t, x t) / partialFst φ (t, x t)) *
          Real.exp (φ (t, x t) / 2) +
        (u (t, x t) / 2) * (ρ₂ (x t) / ρ₁ (x t)) = 0)
    (hsol : isNonautonomousJacobiSol φ B x s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt
      (fun r ↦ deriv x r * Real.exp (φ (r, x r) / 2) +
        2 * ρ₁ (x r) / jacobiTimeLogDeriv φ (r, x r))
      (-(1 / 2) *
        (jacobiTimeLogDeriv φ (t, x t) *
          (1 + (ρ₂ (x t) / ρ₁ (x t)) * Real.exp (-φ (t, x t) / 2))) *
        (deriv x t * Real.exp (φ (t, x t) / 2) +
          2 * ρ₁ (x t) / jacobiTimeLogDeriv φ (t, x t))) t := by
  have hp : (t, x t) ∈ Ω := hx_mem t ht
  have hx1 : HasDerivAt x (deriv x t) t :=
    ((hx.contDiffAt (hs.mem_nhds ht)).differentiableAt (by decide)).hasDerivAt
  have hdx_cd : ContDiffOn ℝ 1 (deriv x) s := hx.deriv_of_isOpen hs le_rfl
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hdx_cd.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le (by norm_num)
  have hφ_comp : HasDerivAt (fun r ↦ φ (r, x r))
      (partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t) t :=
    hasDerivAt_comp_graph_real hΩ hφ1 hp hx1
  have hexp_comp : HasDerivAt (fun r ↦ Real.exp (φ (r, x r) / 2))
      (Real.exp (φ (t, x t) / 2) *
        ((partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t) / 2)) t :=
    (hφ_comp.div_const 2).exp
  have hterm1 : HasDerivAt (fun r ↦ deriv x r * Real.exp (φ (r, x r) / 2))
      (deriv (deriv x) t * Real.exp (φ (t, x t) / 2) +
        deriv x t * (Real.exp (φ (t, x t) / 2) *
          ((partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t) / 2))) t :=
    hx2.mul hexp_comp
  have hρ₁_at : HasDerivAt ρ₁ (deriv ρ₁ (x t)) (x t) :=
    (hρ₁.differentiable one_ne_zero (x t)).hasDerivAt
  have h2ρ₁ : HasDerivAt (fun r ↦ 2 * ρ₁ (x r)) (2 * (deriv ρ₁ (x t) * deriv x t)) t :=
    (hρ₁_at.comp t hx1).const_mul 2
  have hu_cd : ContDiffOn ℝ 1 (jacobiTimeLogDeriv φ) Ω :=
    contDiffOn_jacobiTimeLogDeriv hΩ hφ hφ_fst
  have hu_comp : HasDerivAt (fun r ↦ jacobiTimeLogDeriv φ (r, x r))
      (partialFst (jacobiTimeLogDeriv φ) (t, x t) +
        partialSnd (jacobiTimeLogDeriv φ) (t, x t) * deriv x t) t :=
    hasDerivAt_comp_graph_real hΩ hu_cd hp hx1
  have hterm2 : HasDerivAt (fun r ↦ 2 * ρ₁ (x r) / jacobiTimeLogDeriv φ (r, x r))
      ((2 * (deriv ρ₁ (x t) * deriv x t) * jacobiTimeLogDeriv φ (t, x t) -
          2 * ρ₁ (x t) * (partialFst (jacobiTimeLogDeriv φ) (t, x t) +
            partialSnd (jacobiTimeLogDeriv φ) (t, x t) * deriv x t)) /
        jacobiTimeLogDeriv φ (t, x t) ^ 2) t :=
    h2ρ₁.div hu_comp (hu_ne (t, x t) hp)
  convert hterm1.add hterm2 using 1
  have hode := isNonautonomousJacobiSol_def _ _ _ _ |>.mp hsol t ht
  have hB_t := hB (t, x t) hp
  have hu_fst_t := hu_fst (t, x t) hp
  have hcomp_t := hcompat t ht
  dsimp only at hcomp_t
  have hu_t_ne := hu_ne (t, x t) hp
  have hρ₁_t_ne := hρ₁_ne t ht
  have hexp_half_ne : Real.exp (φ (t, x t) / 2) ≠ 0 := Real.exp_ne_zero _
  have hexp_split : Real.exp (φ (t, x t)) =
      Real.exp (φ (t, x t) / 2) * Real.exp (φ (t, x t) / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_neg : Real.exp (-φ (t, x t) / 2) = (Real.exp (φ (t, x t) / 2))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hB_half : B (t, x t) * Real.exp (φ (t, x t) / 2) =
      ρ₁ (x t) + ρ₂ (x t) * (Real.exp (φ (t, x t) / 2))⁻¹ := by
    apply mul_right_cancel₀ hexp_half_ne
    calc
      B (t, x t) * Real.exp (φ (t, x t) / 2) * Real.exp (φ (t, x t) / 2) =
          B (t, x t) * Real.exp (φ (t, x t)) := by rw [mul_assoc, ← hexp_split]
      _ = ρ₁ (x t) * Real.exp (φ (t, x t) / 2) + ρ₂ (x t) := hB_t
      _ = (ρ₁ (x t) + ρ₂ (x t) * (Real.exp (φ (t, x t) / 2))⁻¹) *
            Real.exp (φ (t, x t) / 2) := by
          rw [add_mul, mul_assoc, inv_mul_cancel₀ hexp_half_ne, mul_one]
  set u₀ := jacobiTimeLogDeriv φ (t, x t)
  have hu₀_def : u₀ = 2 * partialFst (partialFst φ) (t, x t) / partialFst φ (t, x t) +
      partialFst φ (t, x t) := rfl
  rw [hu_fst_t, hexp_neg]
  have hddx : deriv (deriv x) t =
      -((1 / 2) * partialSnd φ (t, x t) * (deriv x t) ^ 2 +
        partialFst φ (t, x t) * deriv x t + B (t, x t)) := by linarith
  rw [hddx]
  have hφ2_eq : partialFst (partialFst φ) (t, x t) / partialFst φ (t, x t) =
      (u₀ - partialFst φ (t, x t)) / 2 := by rw [hu₀_def]; ring
  rw [hφ2_eq] at hcomp_t
  have hcompat_clear :
      2 * deriv ρ₁ (x t) * u₀ - 2 * ρ₁ (x t) * partialSnd (jacobiTimeLogDeriv φ) (t, x t) =
        -(u₀ ^ 2 * (((u₀ - partialFst φ (t, x t)) / 2) * Real.exp (φ (t, x t) / 2) +
          (u₀ / 2) * (ρ₂ (x t) / ρ₁ (x t)))) := by
    have hmul := congrArg (· * u₀ ^ 2) hcomp_t
    simp only [zero_mul] at hmul
    have h1 : 2 * deriv ρ₁ (x t) / u₀ * u₀ ^ 2 = 2 * deriv ρ₁ (x t) * u₀ := by
      field_simp [hu_t_ne]
    have h2 : 2 * ρ₁ (x t) * partialSnd (jacobiTimeLogDeriv φ) (t, x t) / u₀ ^ 2 * u₀ ^ 2 =
        2 * ρ₁ (x t) * partialSnd (jacobiTimeLogDeriv φ) (t, x t) := by
      field_simp [hu_t_ne]
    linear_combination hmul - h1 + h2
  have hlhs_eq :
      -(1 / 2) * (u₀ * (1 + ρ₂ (x t) / ρ₁ (x t) * (Real.exp (φ (t, x t) / 2))⁻¹)) *
          (deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / u₀) =
        -(1 / 2) * u₀ * Real.exp (φ (t, x t) / 2) * deriv x t -
          (1 / 2) * u₀ * (ρ₂ (x t) / ρ₁ (x t)) * deriv x t -
          (ρ₁ (x t) + ρ₂ (x t) * (Real.exp (φ (t, x t) / 2))⁻¹) := by
    field_simp [hu_t_ne, hρ₁_t_ne]; ring
  have hrhs_eq :
      -((1 / 2) * partialSnd φ (t, x t) * deriv x t ^ 2 +
          partialFst φ (t, x t) * deriv x t + B (t, x t)) *
          Real.exp (φ (t, x t) / 2) +
        deriv x t * (Real.exp (φ (t, x t) / 2) *
          ((partialFst φ (t, x t) + partialSnd φ (t, x t) * deriv x t) / 2)) +
        (2 * (deriv ρ₁ (x t) * deriv x t) * u₀ -
          2 * ρ₁ (x t) * (0 + partialSnd (jacobiTimeLogDeriv φ) (t, x t) * deriv x t)) /
          u₀ ^ 2 =
        -(1 / 2) * partialSnd φ (t, x t) * deriv x t ^ 2 * Real.exp (φ (t, x t) / 2) -
          partialFst φ (t, x t) * deriv x t * Real.exp (φ (t, x t) / 2) -
          B (t, x t) * Real.exp (φ (t, x t) / 2) +
          (1 / 2) * partialFst φ (t, x t) * deriv x t * Real.exp (φ (t, x t) / 2) +
          (1 / 2) * partialSnd φ (t, x t) * deriv x t ^ 2 * Real.exp (φ (t, x t) / 2) +
          (2 * deriv ρ₁ (x t) * u₀ -
            2 * ρ₁ (x t) * partialSnd (jacobiTimeLogDeriv φ) (t, x t)) / u₀ ^ 2 * deriv x t := by
    ring
  rw [hlhs_eq, hrhs_eq, hB_half, hcompat_clear]
  field_simp [hu_t_ne]; ring

/-- **Theorem 4** (,  of `arXiv:2203.12219`, with corrected
compatibility conditions from `\eqref{eq:klk}`):
Let `φ` be `C³` on an open set `Ω ⊆ ℝ × ℝ` with `∂_t φ ≠ 0`, let `u = jacobiTimeLogDeriv φ`
satisfy `u ≠ 0` and `∂_t u = 0` on `Ω`, let `ρ₁, ρ₂ : ℝ → ℝ` be `C¹` with `ρ₁(x(t)) ≠ 0`, and
assume `B e^φ = ρ₁ e^{φ/2} + ρ₂` on `Ω` together with the compatibility relation along `(t, x(t))`.
Then `nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x t₀` is constant on any open preconnected
interval `s` (`t₀ ∈ s`) along any `C²` solution `x` of the non-autonomous Jacobi equation
`\ddot{x} + \frac{1}{2}\partial_x\varphi\,\dot{x}^2 + \partial_t\varphi\,\dot{x} + B = 0`. -/
theorem nonautonomousPtNeNonlocalConstant_const
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {s : Set ℝ} (hs : IsOpen s) (hpre : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {φ B : ℝ × ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ} {x : ℝ → ℝ}
    (hx_mem : ∀ t ∈ s, (t, x t) ∈ Ω)
    (hx : ContDiffOn ℝ 2 x s)
    (hφ : ContDiffOn ℝ 3 φ Ω)
    (hφ_fst : ∀ p ∈ Ω, partialFst φ p ≠ 0)
    (hu_ne : ∀ p ∈ Ω, jacobiTimeLogDeriv φ p ≠ 0)
    (hu_fst : ∀ p ∈ Ω, partialFst (jacobiTimeLogDeriv φ) p = 0)
    (hρ₁ : ContDiff ℝ 1 ρ₁) (hρ₂ : ContDiff ℝ 1 ρ₂)
    (hρ₁_ne : ∀ t ∈ s, ρ₁ (x t) ≠ 0)
    (hB : ∀ p ∈ Ω, B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2)
    (hcompat : ∀ t ∈ s,
      let u := jacobiTimeLogDeriv φ
      2 * deriv ρ₁ (x t) / u (t, x t) -
        2 * ρ₁ (x t) * partialSnd u (t, x t) / u (t, x t) ^ 2 +
        (partialFst (partialFst φ) (t, x t) / partialFst φ (t, x t)) *
          Real.exp (φ (t, x t) / 2) +
        (u (t, x t) / 2) * (ρ₂ (x t) / ρ₁ (x t)) = 0)
    (hsol : isNonautonomousJacobiSol φ B x s) :
    isConstOn (nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x t₀) s := by
  let P : ℝ → ℝ := fun t ↦
    deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / jacobiTimeLogDeriv φ (t, x t)
  let G : ℝ → ℝ := fun τ ↦
    jacobiTimeLogDeriv φ (τ, x τ) * (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))
  let E : ℝ → ℝ := fun t ↦ Real.exp ((1 / 2) * ∫ τ in t₀..t, G τ)
  have hG_cont : ContinuousOn G s :=
    continuousOn_nonautonomousPtNe_integrand hΩ hx_mem hx hφ hφ_fst hρ₁ hρ₂ hρ₁_ne
  refine isConstOn_of_hasDerivAt_zero hs hpre fun t ht ↦ ?_
  have hint : ∀ r ∈ s, IntervalIntegrable G volume t₀ r := fun r hr ↦
    (hG_cont.mono (hpre.convex.ordConnected.uIcc_subset ht₀ hr)).intervalIntegrable
  have hInt : HasDerivAt (fun r ↦ ∫ τ in t₀..r, G τ) (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint t ht)
      ⟨s, hs.mem_nhds ht, hG_cont.aestronglyMeasurable hs.measurableSet⟩
      (hG_cont.continuousAt (hs.mem_nhds ht))
  have hE : HasDerivAt E (E t * ((1 / 2) * G t)) t := (hInt.const_mul (1 / 2)).exp
  have hP : HasDerivAt P (-(1 / 2) * G t * P t) t :=
    hasDerivAt_nonautonomousPtNe_prefactor hΩ hs hx_mem hx hφ hφ_fst hu_ne hu_fst hρ₁
      hρ₁_ne hB hcompat hsol ht
  have hPE : HasDerivAt (nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x t₀)
      (-(1 / 2) * G t * P t * E t + P t * (E t * ((1 / 2) * G t))) t :=
    hP.mul hE
  convert hPE using 1
  ring

/-! ### 3. Counterexample to the Printed `\eqref{eq:rr}` Condition -/

/-- Compiling counterexample showing that the printed compatibility condition `\eqref{eq:rr}` in
Theorem 4 ( of `arXiv:2203.12219`) does not suffice by itself:
for `φ(t, q) = t + q`, `ρ₁(q) = 1`, `ρ₂(q) = 1`, `B(t, q) = e^{-(t+q)/2} + e^{-(t+q)}`, and
`x(t) = -t - 2 ln((√3 - 1) / 2)`, all hypotheses of the printed Theorem 4 hold identically on
`ℝ × ℝ` and `ℝ`, yet `nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x 0` takes distinct values at
`t = 0` and `t = 1`. -/
theorem nonautonomousPtNe_errata_counterexample :
    let φ : ℝ × ℝ → ℝ := fun p ↦ p.1 + p.2
    let ρ₁ : ℝ → ℝ := fun _ ↦ 1
    let ρ₂ : ℝ → ℝ := fun _ ↦ 1
    let B : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-(p.1 + p.2) / 2) + Real.exp (-(p.1 + p.2))
    let x : ℝ → ℝ := fun t ↦ -t - 2 * Real.log ((Real.sqrt 3 - 1) / 2)
    (∀ p : ℝ × ℝ, partialFst φ p = 1 ∧ partialFst φ p ≠ 0 ∧
      jacobiTimeLogDeriv φ p = 1 ∧ jacobiTimeLogDeriv φ p ≠ 0 ∧
      B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2 ∧
      deriv ρ₁ p.2 =
        partialFst (fun q ↦ Real.log (partialFst φ q)) p *
          (Real.exp (φ p / 2) + ρ₂ p.2 / ρ₁ p.2)) ∧
      isNonautonomousJacobiSol φ B x Set.univ ∧
      nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x 0 0 ≠
        nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x 0 1 := by
  intro φ ρ₁ ρ₂ B x
  have hφ_fst : ∀ p : ℝ × ℝ, partialFst φ p = 1 := by
    intro p; rw [partialFst_add differentiableAt_id (differentiableAt_const p.2)]; simp
  have hφ_snd : ∀ p : ℝ × ℝ, partialSnd φ p = 1 := by
    intro p; rw [partialSnd_add (differentiableAt_const p.1) differentiableAt_id]; simp
  have hφ_fst2 : ∀ p : ℝ × ℝ, partialFst (partialFst φ) p = 0 := by
    intro p; have hfn : partialFst φ = fun _ ↦ 1 := funext hφ_fst; simp [hfn]
  have hu_eq : ∀ p : ℝ × ℝ, jacobiTimeLogDeriv φ p = 1 := by
    intro p; simp [jacobiTimeLogDeriv_def, hφ_fst, hφ_fst2]
  have hpartA : ∀ p : ℝ × ℝ, partialFst φ p = 1 ∧ partialFst φ p ≠ 0 ∧
      jacobiTimeLogDeriv φ p = 1 ∧ jacobiTimeLogDeriv φ p ≠ 0 ∧
      B p * Real.exp (φ p) = ρ₁ p.2 * Real.exp (φ p / 2) + ρ₂ p.2 ∧
      deriv ρ₁ p.2 =
        partialFst (fun q ↦ Real.log (partialFst φ q)) p *
          (Real.exp (φ p / 2) + ρ₂ p.2 / ρ₁ p.2) := by
    intro p
    refine ⟨hφ_fst p, by rw [hφ_fst p]; exact one_ne_zero,
      hu_eq p, by rw [hu_eq p]; exact one_ne_zero, ?_, ?_⟩
    · dsimp only [B, φ, ρ₁, ρ₂]
      rw [add_mul, ← Real.exp_add, ← Real.exp_add]
      have h1 : -(p.1 + p.2) / 2 + (p.1 + p.2) = (p.1 + p.2) / 2 := by ring
      have h2 : -(p.1 + p.2) + (p.1 + p.2) = 0 := by ring
      rw [h1, h2, Real.exp_zero, one_mul]
    · have hlog : (fun q : ℝ × ℝ ↦ Real.log (partialFst φ q)) = fun _ ↦ 0 := by
        ext q; simp [hφ_fst q]
      simp [ρ₁, hlog]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_gt : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  set c : ℝ := (Real.sqrt 3 - 1) / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hdx : ∀ t : ℝ, deriv x t = -1 := by
    intro t
    have hd : HasDerivAt x (-1) t := by
      convert (hasDerivAt_id t).neg.sub_const (2 * Real.log c) using 1
      ext r; simp [x]; ring
    exact hd.deriv
  have hddx : ∀ t : ℝ, deriv (deriv x) t = 0 := by
    intro t; have hfn : deriv x = fun _ ↦ -1 := funext hdx; rw [hfn]; simp
  have htx : ∀ t : ℝ, t + x t = -2 * Real.log c := by intro t; dsimp [x, c]; ring
  have hB_tx : ∀ t : ℝ, B (t, x t) = 1 / 2 := by
    intro t; dsimp [B]; rw [htx t]
    have h1 : -(-2 * Real.log c) / 2 = Real.log c := by ring
    have h2 : -(-2 * Real.log c) = Real.log (c ^ 2) := by rw [Real.log_pow]; ring
    rw [h1, h2, Real.exp_log hc_pos, Real.exp_log (pow_pos hc_pos 2)]
    dsimp [c]; nlinarith
  have hsol : isNonautonomousJacobiSol φ B x Set.univ := by
    rw [isNonautonomousJacobiSol_def]
    intro t _; rw [hddx t, hdx t, hφ_snd, hφ_fst, hB_tx t]; ring
  refine ⟨hpartA, hsol, ?_⟩
  have hpref : ∀ t : ℝ,
      deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / jacobiTimeLogDeriv φ (t, x t) =
        1 - Real.sqrt 3 := by
    intro t; rw [hdx t, hu_eq]; dsimp [φ, ρ₁]; rw [htx t]
    have h1 : -2 * Real.log c / 2 = Real.log (c⁻¹) := by rw [Real.log_inv]; ring
    rw [h1, Real.exp_log (inv_pos.mpr hc_pos)]
    have hc_inv : c⁻¹ = Real.sqrt 3 + 1 := by
      rw [inv_eq_iff_eq_inv]
      apply mul_right_cancel₀ (show (Real.sqrt 3 + 1) ≠ 0 by linarith)
      rw [inv_mul_cancel₀ (by linarith)]
      dsimp [c]; nlinarith
    rw [hc_inv]; ring
  have hint_const : ∀ τ : ℝ,
      jacobiTimeLogDeriv φ (τ, x τ) *
        (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2)) =
        (1 + Real.sqrt 3) / 2 := by
    intro τ; rw [hu_eq]; dsimp [φ, ρ₁, ρ₂]; rw [htx τ]
    have h1 : -(-2 * Real.log c) / 2 = Real.log c := by ring
    rw [h1, Real.exp_log hc_pos]; dsimp [c]; ring
  have hI0 : nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x 0 0 = 1 - Real.sqrt 3 := by
    rw [nonautonomousPtNeNonlocalConstant_self, hpref 0]
  have hI1 : nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x 0 1 =
      (1 - Real.sqrt 3) * Real.exp ((1 + Real.sqrt 3) / 4) := by
    rw [nonautonomousPtNeNonlocalConstant_def, hpref 1]
    have hint_eq :
        (∫ τ in (0 : ℝ)..1,
          jacobiTimeLogDeriv φ (τ, x τ) *
            (1 + (ρ₂ (x τ) / ρ₁ (x τ)) * Real.exp (-φ (τ, x τ) / 2))) =
          (1 + Real.sqrt 3) / 2 := by
      rw [intervalIntegral.integral_congr (fun τ _ ↦ hint_const τ)]; simp
    rw [hint_eq]; ring_nf
  rw [hI0, hI1]
  intro hEq
  have hne0 : 1 - Real.sqrt 3 ≠ 0 := by linarith
  have hexp1 : Real.exp ((1 + Real.sqrt 3) / 4) = 1 := by
    apply mul_left_cancel₀ hne0; simpa [mul_one] using hEq.symm
  have harg0 : (1 + Real.sqrt 3) / 4 = 0 :=
    Real.exp_injective (hexp1.trans Real.exp_zero.symm)
  linarith

/-! ### 4. Remark 2 — Reduction to Local First Integral -/

/-- **Remark 2** ( of `arXiv:2203.12219`): whenever the integrand of
`\eqref{eq:lkj}` along `(t, x(t))` equals `deriv F t` for a `C¹` function `F : ℝ → ℝ` on an
open preconnected interval `s` containing `t₀`, `nonautonomousPtNeNonlocalConstant` reduces to
a local first integral. -/
theorem nonautonomousPtNe_firstIntegral_remark
    {φ : ℝ × ℝ → ℝ} {ρ₁ ρ₂ : ℝ → ℝ} {x F : ℝ → ℝ} {s : Set ℝ} {t₀ : ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s) (ht₀ : t₀ ∈ s)
    (hF : ContDiffOn ℝ 1 F s)
    (hint : ∀ t ∈ s,
      jacobiTimeLogDeriv φ (t, x t) *
        (1 + (ρ₂ (x t) / ρ₁ (x t)) * Real.exp (-φ (t, x t) / 2)) = deriv F t) :
    ∀ t ∈ s, nonautonomousPtNeNonlocalConstant φ ρ₁ ρ₂ x t₀ t =
      (deriv x t * Real.exp (φ (t, x t) / 2) + 2 * ρ₁ (x t) / jacobiTimeLogDeriv φ (t, x t)) *
        Real.exp ((1 / 2) * (F t - F t₀)) := by
  have hdF : ContDiffOn ℝ 0 (deriv F) s := hF.deriv_of_isOpen hs (by norm_num)
  have hconst := isConstOn_sub_intervalIntegral hs hpre ht₀
    (fun τ hτ ↦ ((hF.contDiffAt (hs.mem_nhds hτ)).differentiableAt one_ne_zero).hasDerivAt)
    hdF.continuousOn
  intro t ht
  have hseg : uIcc t₀ t ⊆ s := hpre.convex.ordConnected.uIcc_subset ht₀ ht
  have heq := hconst t ht t₀ ht₀
  simp only [intervalIntegral.integral_same, sub_zero] at heq
  have hint_F : (∫ τ in t₀..t, deriv F τ) = F t - F t₀ := by linarith
  rw [nonautonomousPtNeNonlocalConstant_def,
    intervalIntegral.integral_congr (fun τ hτ ↦ hint τ (hseg hτ)), hint_F]

/-! ### 5. Application to Non-Autonomous Jacobi Equation -/

/-- Solution predicate for the benchmark non-autonomous Jacobi equation
`\ddot{x} + \frac{1}{2}\dot{x}^2 + \dot{x} + \varrho e^{-(t+x)/2} = 0`. -/
def isAppJacobiSol (ϱ : ℝ) (x : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, deriv (deriv x) t + (1 / 2) * (deriv x t) ^ 2 + deriv x t +
    ϱ * Real.exp (-(t + x t) / 2) = 0

/-- Definitional unfolding of `isAppJacobiSol`. -/
theorem isAppJacobiSol_def (ϱ : ℝ) (x : ℝ → ℝ) (s : Set ℝ) :
    isAppJacobiSol ϱ x s ↔
      ∀ t ∈ s, deriv (deriv x) t + (1 / 2) * (deriv x t) ^ 2 + deriv x t +
        ϱ * Real.exp (-(t + x t) / 2) = 0 := Iff.rfl

/-- First local integral `\mathcal{I} = e^{t/2}(\dot{x} e^{(t+x)/2} + 2\varrho)` for the
non-autonomous Jacobi equation . -/
noncomputable def appJacobiFirstIntegralI (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (t / 2) * (deriv x t * Real.exp ((t + x t) / 2) + 2 * ϱ)

/-- Definitional unfolding of `appJacobiFirstIntegralI`. -/
theorem appJacobiFirstIntegralI_def (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    appJacobiFirstIntegralI ϱ x t =
      Real.exp (t / 2) * (deriv x t * Real.exp ((t + x t) / 2) + 2 * ϱ) := rfl

/-- `appJacobiFirstIntegralI` is the specialization of `nonautonomousPtNeNonlocalConstant` to
`φ(t, q) = t + q`, `ρ₁(q) = ϱ`, `ρ₂(q) = 0`, and `t₀ = 0`. -/
theorem appJacobiFirstIntegralI_eq_nonautonomousPtNeNonlocalConstant
    (ϱ : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    nonautonomousPtNeNonlocalConstant (fun p ↦ p.1 + p.2) (fun _ ↦ ϱ) (fun _ ↦ 0) x 0 t =
      appJacobiFirstIntegralI ϱ x t := by
  have hu : ∀ p : ℝ × ℝ, jacobiTimeLogDeriv (fun q : ℝ × ℝ ↦ q.1 + q.2) p = 1 := by
    intro p
    have h1 : partialFst (fun q : ℝ × ℝ ↦ q.1 + q.2) p = 1 := by
      rw [partialFst_add differentiableAt_id (differentiableAt_const p.2)]; simp
    have h2 : partialFst (partialFst (fun q : ℝ × ℝ ↦ q.1 + q.2)) p = 0 := by
      have hfn : partialFst (fun q : ℝ × ℝ ↦ q.1 + q.2) = fun _ ↦ 1 := by
        ext q; rw [partialFst_add differentiableAt_id (differentiableAt_const q.2)]; simp
      simp [hfn]
    simp [jacobiTimeLogDeriv_def, h1, h2]
  rw [nonautonomousPtNeNonlocalConstant_def, appJacobiFirstIntegralI_def]
  have hint :
      (∫ τ in (0 : ℝ)..t,
        jacobiTimeLogDeriv (fun q : ℝ × ℝ ↦ q.1 + q.2) (τ, x τ) *
          (1 + (0 / ϱ) * Real.exp (-(τ + x τ) / 2))) = t := by
    have hcongr : ∀ τ ∈ uIcc (0 : ℝ) t,
        jacobiTimeLogDeriv (fun q : ℝ × ℝ ↦ q.1 + q.2) (τ, x τ) *
          (1 + (0 / ϱ) * Real.exp (-(τ + x τ) / 2)) = 1 := by
      intro τ _; rw [hu]; ring
    rw [intervalIntegral.integral_congr hcongr]; simp
  rw [hu, hint]; ring_nf

/-- Conservation of `\mathcal{I}` along any `C²` solution of
 on an open preconnected set `s`. -/
theorem appJacobiFirstIntegralI_const {ϱ : ℝ} {x : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s)
    (hx : ContDiffOn ℝ 2 x s) (hsol : isAppJacobiSol ϱ x s) :
    isConstOn (appJacobiFirstIntegralI ϱ x) s := by
  refine isConstOn_of_hasDerivAt_zero hs hpre fun t ht ↦ ?_
  have hx1 : HasDerivAt x (deriv x t) t :=
    ((hx.contDiffAt (hs.mem_nhds ht)).differentiableAt (by decide)).hasDerivAt
  have hdx_cd : ContDiffOn ℝ 1 (deriv x) s := hx.deriv_of_isOpen hs le_rfl
  have hx2 : HasDerivAt (deriv x) (deriv (deriv x) t) t :=
    ((hdx_cd.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hexp1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2)) (Real.exp (t / 2) * (1 / 2)) t :=
    ((hasDerivAt_id t).div_const 2).exp
  have hexp2 : HasDerivAt (fun r : ℝ ↦ Real.exp ((r + x r) / 2))
      (Real.exp ((t + x t) / 2) * ((1 + deriv x t) / 2)) t :=
    (((hasDerivAt_id t).add hx1).div_const 2).exp
  have hprod : HasDerivAt (appJacobiFirstIntegralI ϱ x)
      ((Real.exp (t / 2) * (1 / 2)) * (deriv x t * Real.exp ((t + x t) / 2) + 2 * ϱ) +
        Real.exp (t / 2) *
          (deriv (deriv x) t * Real.exp ((t + x t) / 2) +
            deriv x t * (Real.exp ((t + x t) / 2) * ((1 + deriv x t) / 2)))) t :=
    hexp1.mul ((hx2.mul hexp2).add_const (2 * ϱ))
  convert hprod using 1
  have hode := hsol t ht
  have hexp_cancel : Real.exp ((t + x t) / 2) * Real.exp (-(t + x t) / 2) = 1 := by
    rw [← Real.exp_add]; have h0 : (t + x t) / 2 + -(t + x t) / 2 = 0 := by ring
    rw [h0, Real.exp_zero]
  have hddx : deriv (deriv x) t =
      -((1 / 2) * (deriv x t) ^ 2 + deriv x t + ϱ * Real.exp (-(t + x t) / 2)) := by linarith
  rw [hddx]
  calc
    (0 : ℝ) = -Real.exp (t / 2) * ϱ *
        (Real.exp ((t + x t) / 2) * Real.exp (-(t + x t) / 2) - 1) := by
      rw [hexp_cancel, sub_self, mul_zero]
    _ = Real.exp (t / 2) * (1 / 2) * (deriv x t * Real.exp ((t + x t) / 2) + 2 * ϱ) +
          Real.exp (t / 2) *
            (-((1 / 2) * deriv x t ^ 2 + deriv x t + ϱ * Real.exp (-(t + x t) / 2)) *
                Real.exp ((t + x t) / 2) +
              deriv x t * (Real.exp ((t + x t) / 2) * ((1 + deriv x t) / 2))) := by
      ring

/-- Second local integral
`\mathcal{J} = 2 e^{x/2} + \tilde{\mathcal{I}} e^{-t} - 4\varrho e^{-t/2}`
obtained on a level set `\mathcal{I} = \tilde{\mathcal{I}}`. -/
noncomputable def appJacobiFirstIntegralJ (ϱ I_tilde : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  2 * Real.exp (x t / 2) + I_tilde * Real.exp (-t) - 4 * ϱ * Real.exp (-t / 2)

/-- Definitional unfolding of `appJacobiFirstIntegralJ`. -/
theorem appJacobiFirstIntegralJ_def (ϱ I_tilde : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    appJacobiFirstIntegralJ ϱ I_tilde x t =
      2 * Real.exp (x t / 2) + I_tilde * Real.exp (-t) - 4 * ϱ * Real.exp (-t / 2) := rfl

/-- Conservation of `\mathcal{J}` along any `C¹` trajectory on an open
preconnected set `s` where `appJacobiFirstIntegralI ϱ x` takes the constant value `I_tilde`. -/
theorem appJacobiFirstIntegralJ_const {ϱ I_tilde : ℝ} {x : ℝ → ℝ} {s : Set ℝ}
    (hs : IsOpen s) (hpre : IsPreconnected s)
    (hx : ContDiffOn ℝ 1 x s)
    (hI : ∀ t ∈ s, appJacobiFirstIntegralI ϱ x t = I_tilde) :
    isConstOn (appJacobiFirstIntegralJ ϱ I_tilde x) s := by
  refine isConstOn_of_hasDerivAt_zero hs hpre fun t ht ↦ ?_
  have hx1 : HasDerivAt x (deriv x t) t :=
    ((hx.contDiffAt (hs.mem_nhds ht)).differentiableAt one_ne_zero).hasDerivAt
  have hd1 : HasDerivAt (fun r : ℝ ↦ 2 * Real.exp (x r / 2))
      (2 * (Real.exp (x t / 2) * (deriv x t / 2))) t :=
    (hx1.div_const 2).exp.const_mul 2
  have hd2 : HasDerivAt (fun r : ℝ ↦ I_tilde * Real.exp (-r))
      (I_tilde * (Real.exp (-t) * (-1))) t :=
    (hasDerivAt_id t).neg.exp.const_mul I_tilde
  have hd3 : HasDerivAt (fun r : ℝ ↦ 4 * ϱ * Real.exp (-r / 2))
      (4 * ϱ * (Real.exp (-t / 2) * (-1 / 2))) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -r / 2) (-1 / 2) t := by
      convert (hasDerivAt_id t).neg.div_const 2 using 1
      ext r; simp
    exact hlin.exp.const_mul (4 * ϱ)
  have hsum : HasDerivAt (appJacobiFirstIntegralJ ϱ I_tilde x)
      (2 * (Real.exp (x t / 2) * (deriv x t / 2)) +
        I_tilde * (Real.exp (-t) * (-1)) -
        4 * ϱ * (Real.exp (-t / 2) * (-1 / 2))) t :=
    (hd1.fun_add hd2).fun_sub hd3
  convert hsum using 1
  have hIt := hI t ht
  rw [appJacobiFirstIntegralI_def] at hIt
  have hexp_tx : Real.exp ((t + x t) / 2) = Real.exp (t / 2) * Real.exp (x t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have hexp_t_cancel : Real.exp (-t) * (Real.exp (t / 2) * Real.exp (t / 2)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h0 : -t + (t / 2 + t / 2) = 0 := by ring
    rw [h0, Real.exp_zero]
  have hexp_half_t : Real.exp (-t) * Real.exp (t / 2) = Real.exp (-t / 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [← hIt, hexp_tx]
  calc
    (0 : ℝ) = deriv x t * Real.exp (x t / 2) *
        (1 - Real.exp (-t) * (Real.exp (t / 2) * Real.exp (t / 2))) +
        2 * ϱ * (Real.exp (-t / 2) - Real.exp (-t) * Real.exp (t / 2)) := by
      rw [hexp_t_cancel, hexp_half_t, sub_self, sub_self, mul_zero, mul_zero, add_zero]
    _ = 2 * (Real.exp (x t / 2) * (deriv x t / 2)) +
          Real.exp (t / 2) * (deriv x t * (Real.exp (t / 2) * Real.exp (x t / 2)) + 2 * ϱ) *
            (Real.exp (-t) * -1) -
          4 * ϱ * (Real.exp (-t / 2) * (-1 / 2)) := by
      ring

/-- Explicit two-parameter solution
`x(t) = 2 \ln(2\varrho e^{-t/2} - \frac{1}{2}\tilde{\mathcal{I}} e^{-t} + \tilde{\mathcal{J}})`
of the non-autonomous Jacobi equation . -/
noncomputable def appJacobiExplicitSolution (ϱ I_tilde J_tilde t : ℝ) : ℝ :=
  2 * Real.log (2 * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t) + J_tilde)

/-- Definitional unfolding of `appJacobiExplicitSolution`. -/
theorem appJacobiExplicitSolution_def (ϱ I_tilde J_tilde t : ℝ) :
    appJacobiExplicitSolution ϱ I_tilde J_tilde t =
      2 * Real.log (2 * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t) + J_tilde) :=
  rfl

/-- On any open set `s` where
`0 < 2\varrho e^{-t/2} - \frac{1}{2}\tilde{\mathcal{I}} e^{-t} + \tilde{\mathcal{J}}`,
`appJacobiExplicitSolution ϱ I_tilde J_tilde` solves . -/
theorem appJacobiExplicitSolution_solves {ϱ I_tilde J_tilde : ℝ} {s : Set ℝ}
    (hs : IsOpen s)
    (hpos : ∀ t ∈ s,
      0 < 2 * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t) + J_tilde) :
    isAppJacobiSol ϱ (appJacobiExplicitSolution ϱ I_tilde J_tilde) s := by
  let W : ℝ → ℝ := fun t ↦
    2 * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t) + J_tilde
  let dW : ℝ → ℝ := fun t ↦
    -ϱ * Real.exp (-t / 2) + (1 / 2) * I_tilde * Real.exp (-t)
  let ddW : ℝ → ℝ := fun t ↦
    (1 / 2) * ϱ * Real.exp (-t / 2) - (1 / 2) * I_tilde * Real.exp (-t)
  have hW_deriv : ∀ t : ℝ, HasDerivAt W (dW t) t := by
    intro t
    have hlin : HasDerivAt (fun r : ℝ ↦ -r / 2) (-1 / 2) t := by
      convert (hasDerivAt_id t).neg.div_const 2 using 1
      ext r; simp
    have h1 : HasDerivAt (fun r : ℝ ↦ 2 * ϱ * Real.exp (-r / 2))
        (2 * ϱ * (Real.exp (-t / 2) * (-1 / 2))) t := hlin.exp.const_mul (2 * ϱ)
    have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 2) * I_tilde * Real.exp (-r))
        ((1 / 2) * I_tilde * (Real.exp (-t) * (-1))) t :=
      (hasDerivAt_id t).neg.exp.const_mul ((1 / 2) * I_tilde)
    convert (h1.sub h2).add_const J_tilde using 1
    dsimp [dW]; ring
  have hdW_deriv : ∀ t : ℝ, HasDerivAt dW (ddW t) t := by
    intro t
    have hlin : HasDerivAt (fun r : ℝ ↦ -r / 2) (-1 / 2) t := by
      convert (hasDerivAt_id t).neg.div_const 2 using 1
      ext r; simp
    have h1 : HasDerivAt (fun r : ℝ ↦ -ϱ * Real.exp (-r / 2))
        (-ϱ * (Real.exp (-t / 2) * (-1 / 2))) t := hlin.exp.const_mul (-ϱ)
    have h2 : HasDerivAt (fun r : ℝ ↦ (1 / 2) * I_tilde * Real.exp (-r))
        ((1 / 2) * I_tilde * (Real.exp (-t) * (-1))) t :=
      (hasDerivAt_id t).neg.exp.const_mul ((1 / 2) * I_tilde)
    convert h1.add h2 using 1
    dsimp [ddW]; ring
  have hdx : ∀ t ∈ s, deriv (appJacobiExplicitSolution ϱ I_tilde J_tilde) t = 2 * dW t / W t := by
    intro t ht
    have hW_ne : W t ≠ 0 := (hpos t ht).ne'
    have hd : HasDerivAt (appJacobiExplicitSolution ϱ I_tilde J_tilde)
        (2 * ((W t)⁻¹ * dW t)) t :=
      ((Real.hasDerivAt_log hW_ne).comp t (hW_deriv t)).const_mul 2
    rw [hd.deriv]
    ring
  have hddx : ∀ t ∈ s, deriv (deriv (appJacobiExplicitSolution ϱ I_tilde J_tilde)) t =
      (2 * ddW t * W t - 2 * dW t ^ 2) / W t ^ 2 := by
    intro t ht
    have hW_ne : W t ≠ 0 := (hpos t ht).ne'
    have hquot : HasDerivAt (fun r ↦ 2 * dW r / W r)
        ((2 * ddW t * W t - 2 * dW t * dW t) / W t ^ 2) t :=
      ((hdW_deriv t).const_mul 2).div (hW_deriv t) hW_ne
    have hev : deriv (appJacobiExplicitSolution ϱ I_tilde J_tilde) =ᶠ[𝓝 t]
        fun r ↦ 2 * dW r / W r := by
      filter_upwards [hs.mem_nhds ht] with r hr
      exact hdx r hr
    rw [hev.deriv_eq, hquot.deriv]
    ring
  intro t ht
  have hWt_pos : 0 < W t := hpos t ht
  have hWt_ne : W t ≠ 0 := hWt_pos.ne'
  rw [hddx t ht, hdx t ht]
  have hexp_tx :
      Real.exp (-(t + appJacobiExplicitSolution ϱ I_tilde J_tilde t) / 2) =
        Real.exp (-t / 2) / W t := by
    have harg : -(t + appJacobiExplicitSolution ϱ I_tilde J_tilde t) / 2 =
        -t / 2 + -Real.log (W t) := by
      dsimp [appJacobiExplicitSolution, W]
      ring
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hWt_pos]
    ring
  rw [hexp_tx]
  have hW_id : 2 * ddW t + 2 * dW t + ϱ * Real.exp (-t / 2) = 0 := by
    dsimp [ddW, dW]; ring
  calc
    (2 * ddW t * W t - 2 * dW t ^ 2) / W t ^ 2 +
        1 / 2 * (2 * dW t / W t) ^ 2 + 2 * dW t / W t + ϱ * (Real.exp (-t / 2) / W t) =
      (W t * (2 * ddW t + 2 * dW t + ϱ * Real.exp (-t / 2))) / W t ^ 2 := by
      have h1 : (2 * dW t / W t) ^ 2 = 4 * dW t ^ 2 / W t ^ 2 := by ring_nf
      have h2 : (2 * dW t / W t) = (2 * dW t * W t) / W t ^ 2 := by
        rw [sq, mul_div_mul_right _ _ hWt_ne]
      have h3 : (Real.exp (-t / 2) / W t) = (Real.exp (-t / 2) * W t) / W t ^ 2 := by
        rw [sq, mul_div_mul_right _ _ hWt_ne]
      rw [h1, h2, h3]
      ring
    _ = 0 := by rw [hW_id, mul_zero, zero_div]

end Papers.arxiv_2203_12219
