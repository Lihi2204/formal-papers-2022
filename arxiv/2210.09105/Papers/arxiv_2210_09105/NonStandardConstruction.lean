/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupam Das, Z. E. Musielak, "New Role of
   Null Lagrangians in Derivation of Equations of Motion for Dynamical Systems",
   arXiv:2210.09105 (v2), https://arxiv.org/abs/2210.09105, DOI:
   https://doi.org/10.1088/1402-4896/acbdcf. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Non-Standard Lagrangians from Null Lagrangians and Oscillator Reduction

Formalization of the generalized non-standard Lagrangian construction from null Lagrangians
(`arXiv:2210.09105v2`), its Euler–Lagrange expansion and constraint factorization, the integral
relation between `F` and `G`, the constant-multiplier specialization with a force potential, the
general gauge-function Euler–Lagrange reduction, and the oscillator ODE reduction including the
repaired `G`-equation and counterexamples to the source's additive-constant and positivity-domain
slips.

## Main declarations

* **Constructions**: `Papers.arxiv_2210_09105.nonStandardLagrangian`,
  `Papers.arxiv_2210_09105.corollary1Lagrangian`, `_def` and `@[simp]` lemmas.
* **General expansion & factorization**:
  `Papers.arxiv_2210_09105.eulerLagrange1D_nonStandardLagrangian_raw`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_nonStandardLagrangian_of_constraints`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_nonStandardLagrangian_of_constraints_eq_zero_iff`.
* **Remarks & constant-`M` specialization**:
  `Papers.arxiv_2210_09105.deriv_F_eq_of_constraint`,
  `Papers.arxiv_2210_09105.integral_FG_relation_of_lambda_zero`,
  `Papers.arxiv_2210_09105.integral_FG_relation_of_factor`,
  `Papers.arxiv_2210_09105.integral_FG_relation_of_factor_sub`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_nonStandardLagrangian_of_U_zero_lambda_zero`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_nonStandardLagrangian_of_M_zero_lambda_zero`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_corollary1Lagrangian`,
  `Papers.arxiv_2210_09105.eulerLagrange1D_posOnly_force`.
* **General gauge reduction**: `Papers.arxiv_2210_09105.gaugeQuotientQ`,
  `Papers.arxiv_2210_09105.gaugeInvDerivR`,
  `Papers.arxiv_2210_09105.gaugeQuotientQ_eq_gaugeInvDerivR_mul_totalTimeDeriv`,
  `Papers.arxiv_2210_09105.gaugeReduction_eulerLagrange1D`,
  `Papers.arxiv_2210_09105.gaugeReduction_eulerLagrange1D_timeIndep`,
  `Papers.arxiv_2210_09105.timeIndep_gaugeCoeff_eq_zero`,
  `Papers.arxiv_2210_09105.gaugeReduction_eulerLagrange1D_eq_zero_iff`.
* **Oscillator reduction & Erratum 3**:
  `Papers.arxiv_2210_09105.timeIndep_eomOscillator_iff`,
  `Papers.arxiv_2210_09105.oscillator_ansatz_reduction`,
  `Papers.arxiv_2210_09105.oscillator_ansatz_reduction_pos`,
  `Papers.arxiv_2210_09105.oscillator_ansatz_reduction_neg`,
  `Papers.arxiv_2210_09105.erratum_G_additive_const_plus_fails`,
  `Papers.arxiv_2210_09105.erratum_G_additive_const_plus_witness`,
  `Papers.arxiv_2210_09105.erratum_G_additive_const_minus_fails`,
  `Papers.arxiv_2210_09105.erratum_G_additive_const_minus_witness`,
  `Papers.arxiv_2210_09105.repaired_G_mul_const_plus`,
  `Papers.arxiv_2210_09105.repaired_G_mul_const_minus`,
  `Papers.arxiv_2210_09105.eq_mul_sqrt_one_add_sq_of_G_ode`,
  `Papers.arxiv_2210_09105.arsinh_neg_sqrt_satisfies_constraint`,
  `Papers.arxiv_2210_09105.gaugeDeriv_of_integral_pos_solves_ode`,
  `Papers.arxiv_2210_09105.nonStandardConstruction_joint_witness`.

## Source correspondence

Read against `HO_rd_zm_v12.tex` (`arXiv:2210.09105v2`,
lines 409–565): `\label{non-standard-lagrangian}`, and `\label{G-equation}`.

## Formalization Notes

* **Erratum 3 (`HO_rd_zm_v12.tex`, line 561, `arXiv:2210.09105v2`)**: Solutions of
  `\label{G-equation}` (`dG/du = u / (u^2 ± 1) * G`) are stated with an additive constant
  `√(1 + u^2) + c₀` and `√(u^2 - 1) + c₀`, and the `-1` branch is claimed valid only for `u > 1`.
  For any `c₀ ≠ 0`, the additive forms fail the ODE for every `u ≠ 0` (resp. `1 < |u|`); the
  actual solutions are multiplicative (`c₀ * √(1 + u^2)` and `c₀ * √(u^2 - 1)`), and the `-1`
  branch holds on `1 < |u|` (including `u < -1`, e.g. `u = -2`). Note also line 506 cites the
  `λ = 0` equation while line 509 retains general `λ`, formalized in full generality by
  `Papers.arxiv_2210_09105.gaugeReduction_eulerLagrange1D`.
-/

@[expose] public section

namespace Papers.arxiv_2210_09105

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Non-Standard Lagrangian Constructions -/

section ConstructionDefs

/-- Generalized non-standard Lagrangian constructed from a null Lagrangian `Lnull`, outer scalar
functions `F, G, M : ℝ → ℝ`, and multipliers `Q, R, U : ℝ × ℝ × ℝ → ℝ`:
`Q p * F (Lnull p) + R p * G (Lnull p) + U p * M (Lnull p)`. -/
noncomputable def nonStandardLagrangian (Q R U Lnull : ℝ × ℝ × ℝ → ℝ)
    (F G M : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  Q p * F (Lnull p) + R p * G (Lnull p) + U p * M (Lnull p)

/-- Definitional unfolding of `nonStandardLagrangian`. -/
theorem nonStandardLagrangian_def (Q R U Lnull : ℝ × ℝ × ℝ → ℝ)
    (F G M : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    nonStandardLagrangian Q R U Lnull F G M p =
      Q p * F (Lnull p) + R p * G (Lnull p) + U p * M (Lnull p) := rfl

@[simp, grind =] theorem nonStandardLagrangian_U_zero (Q R Lnull : ℝ × ℝ × ℝ → ℝ)
    (F G M : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    nonStandardLagrangian Q R 0 Lnull F G M p = Q p * F (Lnull p) + R p * G (Lnull p) := by
  simp [nonStandardLagrangian_def]

@[simp, grind =] theorem nonStandardLagrangian_M_zero (Q R U Lnull : ℝ × ℝ × ℝ → ℝ)
    (F G : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    nonStandardLagrangian Q R U Lnull F G 0 p = Q p * F (Lnull p) + R p * G (Lnull p) := by
  simp [nonStandardLagrangian_def]

@[simp] theorem nonStandardLagrangian_Q_zero (R U Lnull : ℝ × ℝ × ℝ → ℝ)
    (F G M : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    nonStandardLagrangian 0 R U Lnull F G M p = R p * G (Lnull p) + U p * M (Lnull p) := by
  simp [nonStandardLagrangian_def]

@[simp] theorem nonStandardLagrangian_R_zero (Q U Lnull : ℝ × ℝ × ℝ → ℝ)
    (F G M : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    nonStandardLagrangian Q 0 U Lnull F G M p = Q p * F (Lnull p) + U p * M (Lnull p) := by
  simp [nonStandardLagrangian_def]

@[simp] theorem nonStandardLagrangian_F_zero (Q R U Lnull : ℝ × ℝ × ℝ → ℝ)
    (G M : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    nonStandardLagrangian Q R U Lnull 0 G M p = R p * G (Lnull p) + U p * M (Lnull p) := by
  simp [nonStandardLagrangian_def]

@[simp] theorem nonStandardLagrangian_G_zero (Q R U Lnull : ℝ × ℝ × ℝ → ℝ)
    (F M : ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    nonStandardLagrangian Q R U Lnull F 0 M p = Q p * F (Lnull p) + U p * M (Lnull p) := by
  simp [nonStandardLagrangian_def]

/-- Constant-third-factor specialization of `nonStandardLagrangian` obtained by taking
`M = fun _ ↦ m`: `Q p * F (Lnull p) + R p * G (Lnull p) + m * U p`. -/
noncomputable def corollary1Lagrangian (Q R U Lnull : ℝ × ℝ × ℝ → ℝ)
    (F G : ℝ → ℝ) (m : ℝ) : ℝ × ℝ × ℝ → ℝ :=
  nonStandardLagrangian Q R U Lnull F G (fun _ ↦ m)

/-- Definitional unfolding of `corollary1Lagrangian`. -/
theorem corollary1Lagrangian_def (Q R U Lnull : ℝ × ℝ × ℝ → ℝ) (F G : ℝ → ℝ) (m : ℝ) :
    corollary1Lagrangian Q R U Lnull F G m =
      nonStandardLagrangian Q R U Lnull F G (fun _ ↦ m) := rfl

@[simp, grind =] theorem corollary1Lagrangian_apply (Q R U Lnull : ℝ × ℝ × ℝ → ℝ)
    (F G : ℝ → ℝ) (m : ℝ) (p : ℝ × ℝ × ℝ) :
    corollary1Lagrangian Q R U Lnull F G m p =
      Q p * F (Lnull p) + R p * G (Lnull p) + m * U p := by
  simp [corollary1Lagrangian_def, nonStandardLagrangian_def, mul_comm m (U p)]

end ConstructionDefs

/-! ### 2. General Euler–Lagrange Expansion and Constraint Factorization -/

section GeneralConstruction

private lemma contDiffAt_jet {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) :
    ContDiffAt ℝ 1 (fun s ↦ (deriv x s, x s, s)) t :=
  (hx.derivWithin (m := 1) le_rfl).prodMk ((hx.of_le one_le_two).prodMk contDiffAt_id)

private lemma contDiffAt_deriv_of_two {H : ℝ → ℝ} {y : ℝ} (hH : ContDiffAt ℝ 2 H y) :
    ContDiffAt ℝ 1 (deriv H) y := by
  have heq : deriv H = fun z ↦ fderiv ℝ H z 1 := funext fun z ↦ by simp
  exact heq ▸ ((hH.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const)

private lemma hasDerivAt_mul_derivComp {A Lnull : ℝ × ℝ × ℝ → ℝ} {H : ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hA : ContDiffAt ℝ 2 A (deriv x t, x t, t)) (hL : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t))
    (hH : ContDiffAt ℝ 2 H (Lnull (deriv x t, x t, t))) (hx : ContDiffAt ℝ 2 x t) :
    DifferentiableAt ℝ
      (fun s ↦ A (deriv x s, x s, s) * deriv H (Lnull (deriv x s, x s, s))) t := by
  have hjet := contDiffAt_jet hx
  have h1 : ContDiffAt ℝ 1 (fun s ↦ A (deriv x s, x s, s)) t := (hA.of_le one_le_two).comp t hjet
  have h2 : ContDiffAt ℝ 1 (fun s ↦ deriv H (Lnull (deriv x s, x s, s))) t := by
    simpa [Function.comp_def] using
      (contDiffAt_deriv_of_two hH).comp t ((hL.of_le one_le_two).comp t hjet)
  exact (h1.mul h2).differentiableAt one_ne_zero

private lemma hasDerivAt_comp_jet {Lnull : ℝ × ℝ × ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t)) (hx : ContDiffAt ℝ 2 x t) :
    HasDerivAt (fun s ↦ Lnull (deriv x s, x s, s))
      (deriv (fun s ↦ Lnull (deriv x s, x s, s)) t) t :=
  (((hL.of_le one_le_two).comp t (contDiffAt_jet hx)).differentiableAt one_ne_zero).hasDerivAt

private lemma hasDerivAt_vel_slice {L : ℝ × ℝ × ℝ → ℝ} {v q s : ℝ}
    (hL : ContDiffAt ℝ 2 L (v, q, s)) :
    HasDerivAt (fun w ↦ L (w, q, s)) (TauCeti.lagrangianVelDeriv L v q s) v := by
  rw [TauCeti.lagrangianVelDeriv_def]
  exact ((hL.of_le one_le_two).differentiableAt one_ne_zero |>.comp v
    (differentiableAt_id.prodMk (differentiableAt_const _))).hasDerivAt

/-- Pointwise Euler–Lagrange expansion of `nonStandardLagrangian Q R U Lnull F G M` along a `C²`
trajectory `x` at `t` when `Q, R, U, Lnull` are `C²` at `(x' t, x t, t)`, `F, G, M` are `C²` at
`Lnull (x' t, x t, t)`, and `TauCeti.eulerLagrange1D Lnull x t = 0`. -/
theorem eulerLagrange1D_nonStandardLagrangian_raw
    {Q R U Lnull : ℝ × ℝ × ℝ → ℝ} {F G M : ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hQ : ContDiffAt ℝ 2 Q (deriv x t, x t, t)) (hR : ContDiffAt ℝ 2 R (deriv x t, x t, t))
    (hU : ContDiffAt ℝ 2 U (deriv x t, x t, t)) (hLnull : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t))
    (hF : ContDiffAt ℝ 2 F (Lnull (deriv x t, x t, t)))
    (hG : ContDiffAt ℝ 2 G (Lnull (deriv x t, x t, t)))
    (hM : ContDiffAt ℝ 2 M (Lnull (deriv x t, x t, t)))
    (hx : ContDiffAt ℝ 2 x t) (hLnull_el : TauCeti.eulerLagrange1D Lnull x t = 0) :
    TauCeti.eulerLagrange1D (nonStandardLagrangian Q R U Lnull F G M) x t =
      (TauCeti.lagrangianVelDeriv Q (deriv x t) (x t) t * deriv F (Lnull (deriv x t, x t, t)) +
        TauCeti.lagrangianVelDeriv R (deriv x t) (x t) t * deriv G (Lnull (deriv x t, x t, t)) +
        TauCeti.lagrangianVelDeriv U (deriv x t) (x t) t * deriv M (Lnull (deriv x t, x t, t))) *
        deriv (fun s ↦ Lnull (deriv x s, x s, s)) t +
      TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
        deriv (fun s ↦ Q (deriv x s, x s, s) * deriv F (Lnull (deriv x s, x s, s)) +
          R (deriv x s, x s, s) * deriv G (Lnull (deriv x s, x s, s)) +
          U (deriv x s, x s, s) * deriv M (Lnull (deriv x s, x s, s))) t +
      TauCeti.eulerLagrange1D Q x t * F (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D R x t * G (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D U x t * M (Lnull (deriv x t, x t, t)) := by
  have h1 : ContDiffAt ℝ 2 (fun p ↦ Q p * F (Lnull p)) (deriv x t, x t, t) :=
    hQ.mul (hF.comp _ hLnull)
  have h2 : ContDiffAt ℝ 2 (fun p ↦ R p * G (Lnull p)) (deriv x t, x t, t) :=
    hR.mul (hG.comp _ hLnull)
  have h3 : ContDiffAt ℝ 2 (fun p ↦ U p * M (Lnull p)) (deriv x t, x t, t) :=
    hU.mul (hM.comp _ hLnull)
  have heq : nonStandardLagrangian Q R U Lnull F G M =
      fun p ↦ (Q p * F (Lnull p) + R p * G (Lnull p)) + U p * M (Lnull p) := by
    ext p; exact nonStandardLagrangian_def Q R U Lnull F G M p
  let f1 : ℝ → ℝ := fun s ↦ Q (deriv x s, x s, s) * deriv F (Lnull (deriv x s, x s, s))
  let f2 : ℝ → ℝ := fun s ↦ R (deriv x s, x s, s) * deriv G (Lnull (deriv x s, x s, s))
  let f3 : ℝ → ℝ := fun s ↦ U (deriv x s, x s, s) * deriv M (Lnull (deriv x s, x s, s))
  have hd1 := hasDerivAt_mul_derivComp hQ hLnull hF hx
  have hd2 := hasDerivAt_mul_derivComp hR hLnull hG hx
  have hd3 := hasDerivAt_mul_derivComp hU hLnull hM hx
  have hd12 : deriv (fun s ↦ f1 s + f2 s + f3 s) t = deriv f1 t + deriv f2 t + deriv f3 t := by
    change deriv ((f1 + f2) + f3) t = deriv f1 t + deriv f2 t + deriv f3 t
    rw [deriv_add (hd1.add hd2) hd3, deriv_add hd1 hd2]
  rw [heq, TauCeti.eulerLagrange1D_add (h1.add h2) h3 hx,
    TauCeti.eulerLagrange1D_add h1 h2 hx, TauCeti.eulerLagrange1D_mul_comp hQ hLnull hF hx,
    TauCeti.eulerLagrange1D_mul_comp hR hLnull hG hx,
    TauCeti.eulerLagrange1D_mul_comp hU hLnull hM hx, hLnull_el, hd12]
  ring

/-- Main factorization identity for `nonStandardLagrangian` under the two local constraints
`Q p = R p * Lnull p` and `Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = lam₀` on an open
neighborhood `W` of `(x' t, x t, t)` with `R (x' t, x t, t) ≠ 0` and `Lnull (x' t, x t, t) ≠ 0`. -/
theorem eulerLagrange1D_nonStandardLagrangian_of_constraints
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {Q R U Lnull : ℝ × ℝ × ℝ → ℝ} {F G M : ℝ → ℝ} {lam₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hR : ContDiffAt ℝ 2 R (deriv x t, x t, t)) (hU : ContDiffAt ℝ 2 U (deriv x t, x t, t))
    (hLnull : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t))
    (hF : ContDiffAt ℝ 2 F (Lnull (deriv x t, x t, t)))
    (hG : ContDiffAt ℝ 2 G (Lnull (deriv x t, x t, t)))
    (hM : ContDiffAt ℝ 2 M (Lnull (deriv x t, x t, t)))
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hQ_eq : ∀ p ∈ W, Q p = R p * Lnull p)
    (h_lam : ∀ p ∈ W, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = lam₀)
    (hR_ne : R (deriv x t, x t, t) ≠ 0) (hL_ne : Lnull (deriv x t, x t, t) ≠ 0)
    (hLnull_el : TauCeti.eulerLagrange1D Lnull x t = 0) :
    TauCeti.eulerLagrange1D (nonStandardLagrangian Q R U Lnull F G M) x t =
      TauCeti.eulerLagrange1D (fun p ↦ R p * Lnull p) x t * F (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D R x t * G (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D U x t * M (Lnull (deriv x t, x t, t)) +
      (lam₀ * (TauCeti.lagrangianVelDeriv R (deriv x t) (x t) t / R (deriv x t, x t, t) +
            TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t / Lnull (deriv x t, x t, t)) +
        TauCeti.lagrangianVelDeriv U (deriv x t) (x t) t *
          deriv M (Lnull (deriv x t, x t, t))) *
        deriv (fun s ↦ Lnull (deriv x s, x s, s)) t +
      TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
        deriv (fun s ↦ U (deriv x s, x s, s) * deriv M (Lnull (deriv x s, x s, s))) t -
      TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
        (R (deriv x t, x t, t) / Lnull (deriv x t, x t, t)) *
        deriv (fun s ↦ G (Lnull (deriv x s, x s, s))) t := by
  have hQ : ContDiffAt ℝ 2 Q (deriv x t, x t, t) :=
    (hR.mul hLnull).congr_of_eventuallyEq (Eventually.mono (hW.mem_nhds ht) hQ_eq)
  have hraw := eulerLagrange1D_nonStandardLagrangian_raw hQ hR hU hLnull hF hG hM hx hLnull_el
  have hEL_Q := TauCeti.eulerLagrange1D_congrOn_open hW hQ_eq (hx.of_le one_le_two) ht
  have hpQ : TauCeti.lagrangianVelDeriv Q (deriv x t) (x t) t =
      TauCeti.lagrangianVelDeriv R (deriv x t) (x t) t * Lnull (deriv x t, x t, t) +
      R (deriv x t, x t, t) * TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t := by
    have hcont : Continuous (fun w : ℝ ↦ (w, x t, t)) :=
      continuous_id.prodMk (continuous_const.prodMk continuous_const)
    have hslice : (fun w ↦ Q (w, x t, t)) =ᶠ[𝓝 (deriv x t)]
        fun w ↦ R (w, x t, t) * Lnull (w, x t, t) :=
      Eventually.mono (hcont.continuousAt.preimage_mem_nhds (hW.mem_nhds ht)) fun w hw ↦
        hQ_eq (w, x t, t) hw
    rw [TauCeti.lagrangianVelDeriv_def, hslice.deriv_eq,
      ((hasDerivAt_vel_slice hR).fun_mul (hasDerivAt_vel_slice hLnull)).deriv]
  have hderiv_sum : deriv (fun s ↦
      Q (deriv x s, x s, s) * deriv F (Lnull (deriv x s, x s, s)) +
      R (deriv x s, x s, s) * deriv G (Lnull (deriv x s, x s, s)) +
      U (deriv x s, x s, s) * deriv M (Lnull (deriv x s, x s, s))) t =
      deriv (fun s ↦ U (deriv x s, x s, s) * deriv M (Lnull (deriv x s, x s, s))) t := by
    have hev : (fun s ↦
        Q (deriv x s, x s, s) * deriv F (Lnull (deriv x s, x s, s)) +
        R (deriv x s, x s, s) * deriv G (Lnull (deriv x s, x s, s)) +
        U (deriv x s, x s, s) * deriv M (Lnull (deriv x s, x s, s))) =ᶠ[𝓝 t]
        fun s ↦ lam₀ + U (deriv x s, x s, s) * deriv M (Lnull (deriv x s, x s, s)) := by
      filter_upwards [(contDiffAt_jet hx).continuousAt.preimage_mem_nhds (hW.mem_nhds ht)] with s hs
      rw [h_lam (deriv x s, x s, s) hs]
    rw [hev.deriv_eq, deriv_const_add']
  have hderiv_G : deriv (fun s ↦ G (Lnull (deriv x s, x s, s))) t =
      deriv G (Lnull (deriv x t, x t, t)) * deriv (fun s ↦ Lnull (deriv x s, x s, s)) t := by
    have hGd := ((hG.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
    simpa [Function.comp_def] using (hGd.comp t (hasDerivAt_comp_jet hLnull hx)).deriv
  have hlam_pt := h_lam (deriv x t, x t, t) ht
  rw [hQ_eq (deriv x t, x t, t) ht] at hlam_pt
  have hF_pt : deriv F (Lnull (deriv x t, x t, t)) =
      (lam₀ - R (deriv x t, x t, t) * deriv G (Lnull (deriv x t, x t, t))) /
        (R (deriv x t, x t, t) * Lnull (deriv x t, x t, t)) := by field_simp; linarith
  rw [hraw, hEL_Q, hpQ, hderiv_sum, hderiv_G, hF_pt]; field_simp; ring

/-- Vanishing equivalence for the Euler–Lagrange equation of `nonStandardLagrangian` under the
local factorization constraints. -/
theorem eulerLagrange1D_nonStandardLagrangian_of_constraints_eq_zero_iff
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {Q R U Lnull : ℝ × ℝ × ℝ → ℝ} {F G M : ℝ → ℝ} {lam₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hR : ContDiffAt ℝ 2 R (deriv x t, x t, t)) (hU : ContDiffAt ℝ 2 U (deriv x t, x t, t))
    (hLnull : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t))
    (hF : ContDiffAt ℝ 2 F (Lnull (deriv x t, x t, t)))
    (hG : ContDiffAt ℝ 2 G (Lnull (deriv x t, x t, t)))
    (hM : ContDiffAt ℝ 2 M (Lnull (deriv x t, x t, t)))
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hQ_eq : ∀ p ∈ W, Q p = R p * Lnull p)
    (h_lam : ∀ p ∈ W, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = lam₀)
    (hR_ne : R (deriv x t, x t, t) ≠ 0) (hL_ne : Lnull (deriv x t, x t, t) ≠ 0)
    (hLnull_el : TauCeti.eulerLagrange1D Lnull x t = 0) :
    TauCeti.eulerLagrange1D (nonStandardLagrangian Q R U Lnull F G M) x t = 0 ↔
      TauCeti.eulerLagrange1D (fun p ↦ R p * Lnull p) x t * F (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D R x t * G (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D U x t * M (Lnull (deriv x t, x t, t)) +
      (lam₀ * (TauCeti.lagrangianVelDeriv R (deriv x t) (x t) t / R (deriv x t, x t, t) +
            TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t / Lnull (deriv x t, x t, t)) +
        TauCeti.lagrangianVelDeriv U (deriv x t) (x t) t *
          deriv M (Lnull (deriv x t, x t, t))) *
        deriv (fun s ↦ Lnull (deriv x s, x s, s)) t +
      TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
        deriv (fun s ↦ U (deriv x s, x s, s) * deriv M (Lnull (deriv x s, x s, s))) t -
      TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
        (R (deriv x t, x t, t) / Lnull (deriv x t, x t, t)) *
        deriv (fun s ↦ G (Lnull (deriv x s, x s, s))) t = 0 := by
  rw [eulerLagrange1D_nonStandardLagrangian_of_constraints hW hR hU hLnull hF hG hM hx ht
    hQ_eq h_lam hR_ne hL_ne hLnull_el]

end GeneralConstruction

/-! ### 3. Remarks, Integral `F`-`G` Relation, and Constant-`M` Specialization -/

section RemarksAndCorollary1

/-- Pointwise algebraic determination of `deriv F (Lnull p)` from the two constraints
`Q p = R p * Lnull p` and `Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = lam₀` at any point
with `R p ≠ 0` and `Lnull p ≠ 0`. -/
theorem deriv_F_eq_of_constraint
    {Q R Lnull : ℝ × ℝ × ℝ → ℝ} {F G : ℝ → ℝ} {lam₀ : ℝ} {p : ℝ × ℝ × ℝ}
    (hQ : Q p = R p * Lnull p)
    (h_lam : Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = lam₀)
    (hR : R p ≠ 0) (hL : Lnull p ≠ 0) :
    deriv F (Lnull p) = lam₀ / (R p * Lnull p) - deriv G (Lnull p) / Lnull p := by
  rw [hQ] at h_lam; field_simp; linarith

private lemma intervalIntegrable_deriv_div_id {G : ℝ → ℝ} {u₀ u : ℝ}
    (hG : ContDiffOn ℝ 1 G (Set.uIcc u₀ u)) (h0 : (0 : ℝ) ∉ Set.uIcc u₀ u) :
    IntervalIntegrable (fun s ↦ deriv G s / s) volume u₀ u := by
  rcases eq_or_ne u₀ u with rfl | hne
  · exact IntervalIntegrable.refl
  · have hud : UniqueDiffOn ℝ (Set.uIcc u₀ u) := uniqueDiffOn_Icc (min_lt_max.mpr hne)
    have hcont : ContinuousOn (fun s ↦ derivWithin G (Set.uIcc u₀ u) s / s) (Set.uIcc u₀ u) :=
      (hG.continuousOn_derivWithin hud le_rfl).div continuousOn_id fun s hs hzero ↦
        h0 (hzero ▸ hs)
    refine hcont.intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    have hpt : ∀ᵐ s ∂volume, s ≠ max u₀ u := by simp [ae_iff]
    filter_upwards [hpt] with s hs_ne hs_mem
    have hs_oo : s ∈ Set.uIoo u₀ u := ⟨hs_mem.1, lt_of_le_of_ne hs_mem.2 hs_ne⟩
    have hnhds : Set.uIcc u₀ u ∈ 𝓝 s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs_oo) Ioo_subset_Icc_self
    have heq : derivWithin G (Set.uIcc u₀ u) s = deriv G s :=
      ((hG.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt.derivWithin
        (hud.uniqueDiffWithinAt (uIoo_subset_uIcc_self hs_oo))
    rw [heq]

private lemma continuousOn_lam_div_mul {R₀ : ℝ → ℝ} {lam₀ u₀ u : ℝ}
    (h0 : (0 : ℝ) ∉ Set.uIcc u₀ u) (hR₀_cont : ContinuousOn R₀ (Set.uIcc u₀ u))
    (hR₀_ne : ∀ s ∈ Set.uIcc u₀ u, R₀ s ≠ 0) :
    ContinuousOn (fun s ↦ lam₀ / (R₀ s * s)) (Set.uIcc u₀ u) :=
  continuousOn_const.div (hR₀_cont.mul continuousOn_id) fun s hs hzero ↦
    (mul_eq_zero.mp hzero).elim (hR₀_ne s hs) fun h2 ↦ h0 (h2 ▸ hs)

/-- Integral recovery of `F` from `G` when `lam₀ = 0`: on any closed interval `uIcc u₀ u` avoiding
`0` whose values are attained by `Lnull` on a region `W` satisfying the constraints with `R ≠ 0`,
`F u - F u₀ = - ∫ s in u₀..u, deriv G s / s`. -/
theorem integral_FG_relation_of_lambda_zero
    {W : Set (ℝ × ℝ × ℝ)} {Q R Lnull : ℝ × ℝ × ℝ → ℝ} {F G : ℝ → ℝ} {u₀ u : ℝ}
    (h0 : (0 : ℝ) ∉ Set.uIcc u₀ u) (hF : ∀ s ∈ Set.uIcc u₀ u, DifferentiableAt ℝ F s)
    (hG : ContDiffOn ℝ 1 G (Set.uIcc u₀ u)) (hQ : ∀ p ∈ W, Q p = R p * Lnull p)
    (h_lam : ∀ p ∈ W, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = 0)
    (hR : ∀ p ∈ W, R p ≠ 0) (h_surj : Set.uIcc u₀ u ⊆ Lnull '' W) :
    F u - F u₀ = - ∫ s in u₀..u, deriv G s / s := by
  have hint := (intervalIntegrable_deriv_div_id hG h0).neg
  have hderiv : ∀ s ∈ Set.uIcc u₀ u, HasDerivAt F (-(deriv G s / s)) s := fun s hs ↦ by
    obtain ⟨p, hpW, rfl⟩ := h_surj hs
    have hEq := deriv_F_eq_of_constraint (hQ p hpW) (h_lam p hpW) (hR p hpW)
      fun hz ↦ h0 (hz ▸ hs)
    rw [zero_div, zero_sub] at hEq
    exact hEq ▸ (hF (Lnull p) hs).hasDerivAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at hi; linarith

/-- Integral recovery of `F` from `G` and `lam₀` when `R p = R₀ (Lnull p)` with `R₀` continuous
and nonvanishing on `uIcc u₀ u`. -/
theorem integral_FG_relation_of_factor
    {W : Set (ℝ × ℝ × ℝ)} {Q R Lnull : ℝ × ℝ × ℝ → ℝ} {F G R₀ : ℝ → ℝ} {lam₀ u₀ u : ℝ}
    (h0 : (0 : ℝ) ∉ Set.uIcc u₀ u) (hF : ∀ s ∈ Set.uIcc u₀ u, DifferentiableAt ℝ F s)
    (hG : ContDiffOn ℝ 1 G (Set.uIcc u₀ u)) (hQ : ∀ p ∈ W, Q p = R p * Lnull p)
    (h_lam : ∀ p ∈ W, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = lam₀)
    (hR_factor : ∀ p ∈ W, R p = R₀ (Lnull p)) (hR₀_cont : ContinuousOn R₀ (Set.uIcc u₀ u))
    (hR₀_ne : ∀ s ∈ Set.uIcc u₀ u, R₀ s ≠ 0) (h_surj : Set.uIcc u₀ u ⊆ Lnull '' W) :
    F u - F u₀ = ∫ s in u₀..u, (lam₀ / (R₀ s * s) - deriv G s / s) := by
  have hint := (continuousOn_lam_div_mul (lam₀ := lam₀) h0 hR₀_cont hR₀_ne).intervalIntegrable.sub
    (intervalIntegrable_deriv_div_id hG h0)
  have hderiv : ∀ s ∈ Set.uIcc u₀ u, HasDerivAt F (lam₀ / (R₀ s * s) - deriv G s / s) s := by
    intro s hs
    obtain ⟨p, hpW, rfl⟩ := h_surj hs
    have hRp : R p = R₀ (Lnull p) := hR_factor p hpW
    have hEq := deriv_F_eq_of_constraint (hQ p hpW) (h_lam p hpW)
      (hRp ▸ hR₀_ne (Lnull p) hs) fun hz ↦ h0 (hz ▸ hs)
    rw [hRp] at hEq
    exact hEq ▸ (hF (Lnull p) hs).hasDerivAt
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Two-integral form of `integral_FG_relation_of_factor` splitting the difference into separate
`lam₀ / (R₀ s * s)` and `deriv G s / s` integrals. -/
theorem integral_FG_relation_of_factor_sub
    {W : Set (ℝ × ℝ × ℝ)} {Q R Lnull : ℝ × ℝ × ℝ → ℝ} {F G R₀ : ℝ → ℝ} {lam₀ u₀ u : ℝ}
    (h0 : (0 : ℝ) ∉ Set.uIcc u₀ u) (hF : ∀ s ∈ Set.uIcc u₀ u, DifferentiableAt ℝ F s)
    (hG : ContDiffOn ℝ 1 G (Set.uIcc u₀ u)) (hQ : ∀ p ∈ W, Q p = R p * Lnull p)
    (h_lam : ∀ p ∈ W, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = lam₀)
    (hR_factor : ∀ p ∈ W, R p = R₀ (Lnull p)) (hR₀_cont : ContinuousOn R₀ (Set.uIcc u₀ u))
    (hR₀_ne : ∀ s ∈ Set.uIcc u₀ u, R₀ s ≠ 0) (h_surj : Set.uIcc u₀ u ⊆ Lnull '' W) :
    F u - F u₀ = (∫ s in u₀..u, lam₀ / (R₀ s * s)) - ∫ s in u₀..u, deriv G s / s := by
  rw [integral_FG_relation_of_factor h0 hF hG hQ h_lam hR_factor hR₀_cont hR₀_ne h_surj,
    intervalIntegral.integral_sub
      (continuousOn_lam_div_mul (lam₀ := lam₀) h0 hR₀_cont hR₀_ne).intervalIntegrable
      (intervalIntegrable_deriv_div_id hG h0)]

/-- Simplified Euler–Lagrange expansion when `U = 0` and `lam₀ = 0`. -/
theorem eulerLagrange1D_nonStandardLagrangian_of_U_zero_lambda_zero
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {Q R Lnull : ℝ × ℝ × ℝ → ℝ} {F G M : ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hR : ContDiffAt ℝ 2 R (deriv x t, x t, t)) (hLnull : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t))
    (hF : ContDiffAt ℝ 2 F (Lnull (deriv x t, x t, t)))
    (hG : ContDiffAt ℝ 2 G (Lnull (deriv x t, x t, t)))
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hQ_eq : ∀ p ∈ W, Q p = R p * Lnull p)
    (h_lam : ∀ p ∈ W, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = 0)
    (hR_ne : R (deriv x t, x t, t) ≠ 0) (hL_ne : Lnull (deriv x t, x t, t) ≠ 0)
    (hLnull_el : TauCeti.eulerLagrange1D Lnull x t = 0) :
    TauCeti.eulerLagrange1D (nonStandardLagrangian Q R 0 Lnull F G M) x t =
      TauCeti.eulerLagrange1D (fun p ↦ R p * Lnull p) x t * F (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D R x t * G (Lnull (deriv x t, x t, t)) -
      TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
        (R (deriv x t, x t, t) / Lnull (deriv x t, x t, t)) *
        deriv (fun s ↦ G (Lnull (deriv x s, x s, s))) t := by
  have heq : nonStandardLagrangian Q R 0 Lnull F G M = nonStandardLagrangian Q R 0 Lnull F G 0 := by
    ext p; simp
  rw [heq]
  have hmain := eulerLagrange1D_nonStandardLagrangian_of_constraints (U := 0) (M := 0) hW hR
    contDiffAt_const hLnull hF hG contDiffAt_const hx ht hQ_eq h_lam hR_ne hL_ne hLnull_el
  simpa [TauCeti.eulerLagrange1D_zero, TauCeti.lagrangianVelDeriv_zero] using hmain

/-- Simplified Euler–Lagrange expansion when `M = 0` and `lam₀ = 0`. -/
theorem eulerLagrange1D_nonStandardLagrangian_of_M_zero_lambda_zero
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {Q R U Lnull : ℝ × ℝ × ℝ → ℝ} {F G : ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hR : ContDiffAt ℝ 2 R (deriv x t, x t, t)) (hLnull : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t))
    (hF : ContDiffAt ℝ 2 F (Lnull (deriv x t, x t, t)))
    (hG : ContDiffAt ℝ 2 G (Lnull (deriv x t, x t, t)))
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hQ_eq : ∀ p ∈ W, Q p = R p * Lnull p)
    (h_lam : ∀ p ∈ W, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = 0)
    (hR_ne : R (deriv x t, x t, t) ≠ 0) (hL_ne : Lnull (deriv x t, x t, t) ≠ 0)
    (hLnull_el : TauCeti.eulerLagrange1D Lnull x t = 0) :
    TauCeti.eulerLagrange1D (nonStandardLagrangian Q R U Lnull F G 0) x t =
      TauCeti.eulerLagrange1D (fun p ↦ R p * Lnull p) x t * F (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D R x t * G (Lnull (deriv x t, x t, t)) -
      TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
        (R (deriv x t, x t, t) / Lnull (deriv x t, x t, t)) *
        deriv (fun s ↦ G (Lnull (deriv x s, x s, s))) t := by
  have heq : nonStandardLagrangian Q R U Lnull F G 0 = nonStandardLagrangian Q R 0 Lnull F G 0 := by
    ext p; simp
  rw [heq]
  exact eulerLagrange1D_nonStandardLagrangian_of_U_zero_lambda_zero hW hR hLnull hF hG hx ht
    hQ_eq h_lam hR_ne hL_ne hLnull_el

/-- Euler–Lagrange expansion for the constant-third-factor specialization
`corollary1Lagrangian Q R U Lnull F G m` under the two local constraints. -/
theorem eulerLagrange1D_corollary1Lagrangian
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    {Q R U Lnull : ℝ × ℝ × ℝ → ℝ} {F G : ℝ → ℝ} {m lam₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hR : ContDiffAt ℝ 2 R (deriv x t, x t, t)) (hU : ContDiffAt ℝ 2 U (deriv x t, x t, t))
    (hLnull : ContDiffAt ℝ 2 Lnull (deriv x t, x t, t))
    (hF : ContDiffAt ℝ 2 F (Lnull (deriv x t, x t, t)))
    (hG : ContDiffAt ℝ 2 G (Lnull (deriv x t, x t, t)))
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hQ_eq : ∀ p ∈ W, Q p = R p * Lnull p)
    (h_lam : ∀ p ∈ W, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = lam₀)
    (hR_ne : R (deriv x t, x t, t) ≠ 0) (hL_ne : Lnull (deriv x t, x t, t) ≠ 0)
    (hLnull_el : TauCeti.eulerLagrange1D Lnull x t = 0) :
    TauCeti.eulerLagrange1D (corollary1Lagrangian Q R U Lnull F G m) x t =
      TauCeti.eulerLagrange1D (fun p ↦ R p * Lnull p) x t * F (Lnull (deriv x t, x t, t)) +
      TauCeti.eulerLagrange1D R x t * G (Lnull (deriv x t, x t, t)) +
      m * TauCeti.eulerLagrange1D U x t +
      lam₀ * (TauCeti.lagrangianVelDeriv R (deriv x t) (x t) t / R (deriv x t, x t, t) +
          TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t / Lnull (deriv x t, x t, t)) *
        deriv (fun s ↦ Lnull (deriv x s, x s, s)) t -
      TauCeti.lagrangianVelDeriv Lnull (deriv x t) (x t) t *
        (R (deriv x t, x t, t) / Lnull (deriv x t, x t, t)) *
        deriv (fun s ↦ G (Lnull (deriv x s, x s, s))) t := by
  have hmain := eulerLagrange1D_nonStandardLagrangian_of_constraints (M := fun _ ↦ m) hW hR hU
    hLnull hF hG contDiffAt_const hx ht hQ_eq h_lam hR_ne hL_ne hLnull_el
  rw [corollary1Lagrangian_def, hmain]
  have hd0 : deriv (fun _ : ℝ ↦ m) (Lnull (deriv x t, x t, t)) = 0 := deriv_const _ m
  have hdU0 : deriv (fun s ↦ U (deriv x s, x s, s) * deriv (fun _ : ℝ ↦ m)
      (Lnull (deriv x s, x s, s))) t = 0 := by simp [deriv_const]
  rw [hd0, hdU0]; ring

/-- When `U (v, q, s) = U₀ (q, s)` depends only on position and time, its Euler–Lagrange term
reduces to `-partialFst U₀ (x t, t)`. -/
theorem eulerLagrange1D_posOnly_force (U₀ : ℝ × ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    TauCeti.eulerLagrange1D (fun (_, q, s) ↦ U₀ (q, s)) x t = -partialFst U₀ (x t, t) :=
  TauCeti.eulerLagrange1D_posOnly_eq_neg_partialFst U₀ x t

end RemarksAndCorollary1

/-! ### 4. General Gauge Reduction -/

section GaugeReduction

/-- Quotient multiplier `Q(v, q, s) = v + ∂₂Φ(q, s) / ∂₁Φ(q, s)` induced by a gauge function
`Φ : ℝ × ℝ → ℝ` with `Lnull = totalTimeDeriv Φ`. -/
noncomputable def gaugeQuotientQ (Φ : ℝ × ℝ → ℝ) (v q s : ℝ) : ℝ :=
  v + partialSnd Φ (q, s) / partialFst Φ (q, s)

/-- Reciprocal gauge multiplier `R(v, q, s) = (∂₁Φ(q, s))⁻¹` induced by a gauge function
`Φ : ℝ × ℝ → ℝ`. -/
noncomputable def gaugeInvDerivR (Φ : ℝ × ℝ → ℝ) (_ q s : ℝ) : ℝ :=
  (partialFst Φ (q, s))⁻¹

/-- Definitional unfolding of `gaugeQuotientQ`. -/
theorem gaugeQuotientQ_def (Φ : ℝ × ℝ → ℝ) (v q s : ℝ) :
    gaugeQuotientQ Φ v q s = v + partialSnd Φ (q, s) / partialFst Φ (q, s) := rfl

/-- Definitional unfolding of `gaugeInvDerivR`. -/
theorem gaugeInvDerivR_def (Φ : ℝ × ℝ → ℝ) (v q s : ℝ) :
    gaugeInvDerivR Φ v q s = (partialFst Φ (q, s))⁻¹ := rfl

@[simp] theorem gaugeQuotientQ_timeIndep (Φ₀ : ℝ → ℝ) (v q s : ℝ) :
    gaugeQuotientQ (fun p ↦ Φ₀ p.1) v q s = v := by simp [gaugeQuotientQ_def]

@[simp] theorem gaugeInvDerivR_timeIndep (Φ₀ : ℝ → ℝ) (v q s : ℝ) :
    gaugeInvDerivR (fun p ↦ Φ₀ p.1) v q s = (deriv Φ₀ q)⁻¹ := by simp [gaugeInvDerivR_def]

/-- Algebraic factorization `gaugeQuotientQ Φ v q s = gaugeInvDerivR Φ v q s * totalTimeDeriv Φ`
whenever `partialFst Φ (q, s) ≠ 0`. -/
theorem gaugeQuotientQ_eq_gaugeInvDerivR_mul_totalTimeDeriv {Φ : ℝ × ℝ → ℝ} {v q s : ℝ}
    (hΦ' : partialFst Φ (q, s) ≠ 0) :
    gaugeQuotientQ Φ v q s = gaugeInvDerivR Φ v q s * TauCeti.totalTimeDeriv Φ v q s := by
  rw [gaugeQuotientQ_def, gaugeInvDerivR_def, TauCeti.totalTimeDeriv_def]; field_simp

private lemma contDiffAt_gaugeInvDerivR {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) (hΦ' : ∀ p ∈ Ω, partialFst Φ p ≠ 0)
    {p : ℝ × ℝ × ℝ} (hp : (p.2.1, p.2.2) ∈ Ω) :
    ContDiffAt ℝ 2 (fun (v, q, s) ↦ gaugeInvDerivR Φ v q s) p := by
  have h1 : ContDiffAt ℝ 2 (partialFst Φ) (p.2.1, p.2.2) :=
    (hΦ.partialFst hΩ).contDiffAt (hΩ.mem_nhds hp)
  have h2 := (h1.inv (hΦ' _ hp)).comp p (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun ⟨_, _, _⟩ ↦ rfl)

private lemma contDiffAt_totalTimeDeriv_triple {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) {p : ℝ × ℝ × ℝ} (hp : (p.2.1, p.2.2) ∈ Ω) :
    ContDiffAt ℝ 2 (fun (v, q, s) ↦ TauCeti.totalTimeDeriv Φ v q s) p := by
  have hfst : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ partialFst Φ (z.2.1, z.2.2)) p :=
    ((hΦ.partialFst hΩ).contDiffAt (hΩ.mem_nhds hp)).comp p
      (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)
  have hsnd : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ partialSnd Φ (z.2.1, z.2.2)) p :=
    ((hΦ.partialSnd hΩ).contDiffAt (hΩ.mem_nhds hp)).comp p
      (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd)
  exact ((hfst.mul contDiffAt_fst).add hsnd).congr_of_eventuallyEq
    (Eventually.of_forall fun ⟨v, q, s⟩ ↦ (TauCeti.totalTimeDeriv_def Φ v q s).symm)

private lemma eulerLagrange1D_gaugeQuotientQ {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) (hΦ' : ∀ p ∈ Ω, partialFst Φ p ≠ 0)
    {x : ℝ → ℝ} {t : ℝ} (hx : ContDiffAt ℝ 2 x t) (hxt : (x t, t) ∈ Ω) :
    TauCeti.eulerLagrange1D (fun (v, q, s) ↦ gaugeQuotientQ Φ v q s) x t =
      (partialSnd Φ (x t, t) * partialFst (partialFst Φ) (x t, t) -
          partialFst (partialSnd Φ) (x t, t) * partialFst Φ (x t, t)) /
        partialFst Φ (x t, t) ^ 2 := by
  have hfst1 : ContDiffOn ℝ 1 (partialFst Φ) Ω := (hΦ.partialFst hΩ).of_le one_le_two
  have hsnd1 : ContDiffOn ℝ 1 (partialSnd Φ) Ω := (hΦ.partialSnd hΩ).of_le one_le_two
  have hEL := TauCeti.eulerLagrange1D_affineVel_eq_sub hΩ
    (B := fun _ ↦ (1 : ℝ)) (C := fun p ↦ partialSnd Φ p / partialFst Φ p)
    contDiffOn_const (hsnd1.div hfst1 hΦ') hx hxt
  have heq : (fun (v, q, s) ↦ gaugeQuotientQ Φ v q s) =
      fun (v, q, s) ↦ (1 : ℝ) * v + partialSnd Φ (q, s) / partialFst Φ (q, s) := by
    ext ⟨v, q, s⟩; simp [gaugeQuotientQ_def]
  rw [heq, hEL, partialSnd_const, zero_sub,
    ContDiffOn.partialFst_div hsnd1 hfst1 hΩ hxt (hΦ' _ hxt)]
  ring

private lemma eulerLagrange1D_gaugeInvDerivR {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) (hΦ' : ∀ p ∈ Ω, partialFst Φ p ≠ 0)
    {x : ℝ → ℝ} {t : ℝ} (hxt : (x t, t) ∈ Ω) :
    TauCeti.eulerLagrange1D (fun (v, q, s) ↦ gaugeInvDerivR Φ v q s) x t =
      partialFst (partialFst Φ) (x t, t) / partialFst Φ (x t, t) ^ 2 := by
  have heq : (fun (v, q, s) ↦ gaugeInvDerivR Φ v q s) =
      fun (_, q, s) ↦ (fun p ↦ (partialFst Φ p)⁻¹) (q, s) := by
    ext ⟨v, q, s⟩; exact gaugeInvDerivR_def Φ v q s
  have hfst1 : ContDiffOn ℝ 1 (partialFst Φ) Ω := (hΦ.partialFst hΩ).of_le one_le_two
  rw [heq, TauCeti.eulerLagrange1D_posOnly_eq_neg_partialFst (fun p ↦ (partialFst Φ p)⁻¹) x t,
    partialFst_inv (hfst1.differentiableAt_fst hΩ le_rfl hxt) (hΦ' _ hxt)]
  ring

/-- General gauge-function Euler–Lagrange reduction: substituting `Lnull = totalTimeDeriv Φ`,
`Q = gaugeQuotientQ Φ`, `R = gaugeInvDerivR Φ`, and `U = M = 0` turns the non-standard
Euler–Lagrange expression into a three-term expression in `G (Lnull)`, `dLnull/dt`, and
`F (Lnull)`. -/
theorem gaugeReduction_eulerLagrange1D
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) (hΦ' : ∀ p ∈ Ω, partialFst Φ p ≠ 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hW_sub : ∀ p ∈ W, (p.2.1, p.2.2) ∈ Ω)
    {F G : ℝ → ℝ} {lam₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t))
    (hG : ContDiffAt ℝ 2 G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t))
    (h_lam : ∀ p ∈ W,
      gaugeQuotientQ Φ p.1 p.2.1 p.2.2 * deriv F (TauCeti.totalTimeDeriv Φ p.1 p.2.1 p.2.2) +
        gaugeInvDerivR Φ p.1 p.2.1 p.2.2 * deriv G (TauCeti.totalTimeDeriv Φ p.1 p.2.1 p.2.2) =
        lam₀)
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hL_ne : TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t ≠ 0) :
    TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, q, s) ↦ gaugeQuotientQ Φ v q s)
        (fun (v, q, s) ↦ gaugeInvDerivR Φ v q s) 0
        (fun (v, q, s) ↦ TauCeti.totalTimeDeriv Φ v q s) F G 0) x t =
      partialFst (partialFst Φ) (x t, t) / partialFst Φ (x t, t) ^ 2 *
        G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t) +
      (lam₀ * partialFst Φ (x t, t) - deriv G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t)) /
        TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t *
        deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s) t +
      (partialSnd Φ (x t, t) * partialFst (partialFst Φ) (x t, t) -
          partialFst (partialSnd Φ) (x t, t) * partialFst Φ (x t, t)) /
        partialFst Φ (x t, t) ^ 2 * F (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t) := by
  have hxt : (x t, t) ∈ Ω := hW_sub (deriv x t, x t, t) ht
  have hR := contDiffAt_gaugeInvDerivR (p := (deriv x t, x t, t)) hΩ hΦ hΦ' hxt
  have hL := contDiffAt_totalTimeDeriv_triple (p := (deriv x t, x t, t)) hΩ hΦ hxt
  have hQ_eq : ∀ p ∈ W, gaugeQuotientQ Φ p.1 p.2.1 p.2.2 =
      gaugeInvDerivR Φ p.1 p.2.1 p.2.2 * TauCeti.totalTimeDeriv Φ p.1 p.2.1 p.2.2 :=
    fun p hp ↦ gaugeQuotientQ_eq_gaugeInvDerivR_mul_totalTimeDeriv (hΦ' _ (hW_sub p hp))
  have hR_ne : gaugeInvDerivR Φ (deriv x t) (x t) t ≠ 0 := by
    rw [gaugeInvDerivR_def]; exact inv_ne_zero (hΦ' _ hxt)
  have hLnull_el : TauCeti.eulerLagrange1D
      (fun (v, q, s) ↦ TauCeti.totalTimeDeriv Φ v q s) x t = 0 :=
    TauCeti.eulerLagrange1D_totalTimeDeriv_eq_zero hΩ (hΦ.of_le (by norm_num)) hx hxt
  have hmain := eulerLagrange1D_nonStandardLagrangian_of_constraints (U := 0) (M := 0) hW hR
    contDiffAt_const hL hF hG contDiffAt_const hx ht hQ_eq h_lam hR_ne hL_ne hLnull_el
  have hEL_RL : TauCeti.eulerLagrange1D
      (fun p ↦ (fun (v, q, s) ↦ gaugeInvDerivR Φ v q s) p *
        TauCeti.totalTimeDeriv Φ p.1 p.2.1 p.2.2) x t =
      (partialSnd Φ (x t, t) * partialFst (partialFst Φ) (x t, t) -
          partialFst (partialSnd Φ) (x t, t) * partialFst Φ (x t, t)) /
        partialFst Φ (x t, t) ^ 2 := by
    rw [← TauCeti.eulerLagrange1D_congrOn_open hW hQ_eq (hx.of_le one_le_two) ht]
    exact eulerLagrange1D_gaugeQuotientQ hΩ hΦ hΦ' hx hxt
  have hpR : TauCeti.lagrangianVelDeriv (fun (v, q, s) ↦ gaugeInvDerivR Φ v q s)
      (deriv x t) (x t) t = 0 := by
    rw [TauCeti.lagrangianVelDeriv_def]; simp [gaugeInvDerivR_def]
  have hderiv_G : deriv (fun s ↦ G (TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s)) t =
      deriv G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t) *
        deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s) t := by
    have hGd := ((hG.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt
    have hL' : HasDerivAt (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s)
        (deriv (fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s) t) t :=
      hasDerivAt_comp_jet hL hx
    exact (HasDerivAt.comp t (h := fun s ↦ TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s)
      hGd hL').deriv
  have h0U : deriv (fun s ↦ (0 : ℝ × ℝ × ℝ → ℝ) (deriv x s, x s, s) *
      deriv (0 : ℝ → ℝ) (TauCeti.totalTimeDeriv Φ (deriv x s) (x s) s)) t = 0 := by simp
  rw [hmain, hEL_RL, eulerLagrange1D_gaugeInvDerivR hΩ hΦ hΦ' hxt, hpR,
    TauCeti.lagrangianVelDeriv_totalTimeDeriv Φ (deriv x t) (x t) t, hderiv_G, h0U]
  simp only [TauCeti.eulerLagrange1D_zero, TauCeti.lagrangianVelDeriv_zero, zero_mul,
    add_zero, gaugeInvDerivR_def]
  have hΦ'ne : partialFst Φ (x t, t) ≠ 0 := hΦ' _ hxt
  field_simp; ring

/-- Vanishing of the third coefficient in `gaugeReduction_eulerLagrange1D` when the gauge
function `Φ(q, s) = Φ₀ q` is explicitly time-independent. -/
theorem timeIndep_gaugeCoeff_eq_zero (Φ₀ : ℝ → ℝ) (q s : ℝ) :
    (partialSnd (fun p : ℝ × ℝ ↦ Φ₀ p.1) (q, s) *
        partialFst (partialFst (fun p : ℝ × ℝ ↦ Φ₀ p.1)) (q, s) -
      partialFst (partialSnd (fun p : ℝ × ℝ ↦ Φ₀ p.1)) (q, s) *
        partialFst (fun p : ℝ × ℝ ↦ Φ₀ p.1) (q, s)) /
      partialFst (fun p : ℝ × ℝ ↦ Φ₀ p.1) (q, s) ^ 2 = 0 := by
  have hsnd : partialSnd (fun p : ℝ × ℝ ↦ Φ₀ p.1) = fun _ ↦ 0 := funext fun _ ↦ by simp
  rw [hsnd, partialFst_const]; simp

private lemma timeIndep_nonStandardLagrangian_eq (Φ₀ : ℝ → ℝ) (F G : ℝ → ℝ) :
    nonStandardLagrangian (fun (v, q, s) ↦ gaugeQuotientQ (fun p ↦ Φ₀ p.1) v q s)
      (fun (v, q, s) ↦ gaugeInvDerivR (fun p ↦ Φ₀ p.1) v q s) 0
      (fun (v, q, s) ↦ TauCeti.totalTimeDeriv (fun p ↦ Φ₀ p.1) v q s) F G 0 =
      nonStandardLagrangian (fun (v, _, _) ↦ v) (fun (_, q, _) ↦ (deriv Φ₀ q)⁻¹)
        0 (fun (v, q, _) ↦ deriv Φ₀ q * v) F G 0 := by
  ext ⟨v, q, s⟩; simp [nonStandardLagrangian_def, TauCeti.totalTimeDeriv_def]

private lemma timeIndep_totalTimeDeriv_eq (Φ₀ : ℝ → ℝ) (v q s : ℝ) :
    TauCeti.totalTimeDeriv (fun p ↦ Φ₀ p.1) v q s = deriv Φ₀ q * v := by
  rw [TauCeti.totalTimeDeriv_def, partialFst_comp_fst, partialSnd_comp_fst, add_zero]

private lemma timeIndep_partialFst_partialFst (Φ₀ : ℝ → ℝ) (q s : ℝ) :
    partialFst (partialFst (fun p : ℝ × ℝ ↦ Φ₀ p.1)) (q, s) = deriv (deriv Φ₀) q := by
  change partialFst (fun p : ℝ × ℝ ↦ deriv Φ₀ p.1) (q, s) = deriv (deriv Φ₀) q; simp

private lemma timeIndep_contDiff {I : Set ℝ} {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 3 Φ₀ I) :
    ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ Φ₀ p.1) (I ×ˢ Set.univ) :=
  hΦ₀.comp contDiffOn_fst fun _ hp ↦ hp.1

private lemma timeIndep_partialFst_ne {I : Set ℝ} {Φ₀ : ℝ → ℝ}
    (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0) :
    ∀ p ∈ I ×ˢ (Set.univ : Set ℝ), partialFst (fun q : ℝ × ℝ ↦ Φ₀ q.1) p ≠ 0 := by
  intro p hp; rw [partialFst_comp_fst]; exact hΦ₀' p.1 hp.1

/-- Time-independent specialization of `gaugeReduction_eulerLagrange1D` for `Φ(q, s) = Φ₀ q`:
the `F(Lnull)` term drops out completely. -/
theorem gaugeReduction_eulerLagrange1D_timeIndep
    {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 3 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hW_sub : ∀ p ∈ W, p.2.1 ∈ I)
    {F G : ℝ → ℝ} {lam₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (deriv Φ₀ (x t) * deriv x t))
    (hG : ContDiffAt ℝ 2 G (deriv Φ₀ (x t) * deriv x t))
    (h_lam : ∀ p ∈ W, p.1 * deriv F (deriv Φ₀ p.2.1 * p.1) +
        (deriv Φ₀ p.2.1)⁻¹ * deriv G (deriv Φ₀ p.2.1 * p.1) = lam₀)
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hL_ne : deriv Φ₀ (x t) * deriv x t ≠ 0) :
    TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, _, _) ↦ v) (fun (_, q, _) ↦ (deriv Φ₀ q)⁻¹)
        0 (fun (v, q, _) ↦ deriv Φ₀ q * v) F G 0) x t =
      deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 2 * G (deriv Φ₀ (x t) * deriv x t) +
      (lam₀ * deriv Φ₀ (x t) - deriv G (deriv Φ₀ (x t) * deriv x t)) /
        (deriv Φ₀ (x t) * deriv x t) * deriv (fun s ↦ deriv Φ₀ (x s) * deriv x s) t := by
  have hmain := gaugeReduction_eulerLagrange1D (F := F) (G := G) (lam₀ := lam₀)
    (hI.prod isOpen_univ) (timeIndep_contDiff hΦ₀) (timeIndep_partialFst_ne hΦ₀') hW
    (fun p hp ↦ ⟨hW_sub p hp, Set.mem_univ _⟩)
    (by rwa [timeIndep_totalTimeDeriv_eq]) (by rwa [timeIndep_totalTimeDeriv_eq])
    (fun p hp ↦ by simpa [timeIndep_totalTimeDeriv_eq] using h_lam p hp)
    hx ht (by rwa [timeIndep_totalTimeDeriv_eq])
  rw [timeIndep_nonStandardLagrangian_eq] at hmain
  rw [hmain, timeIndep_gaugeCoeff_eq_zero Φ₀ (x t) t, zero_mul, add_zero,
    timeIndep_partialFst_partialFst, partialFst_comp_fst]
  simp only [timeIndep_totalTimeDeriv_eq]

/-- Modified second-order ODE equivalence under general gauge reduction when
`lam₀ * ∂₁Φ(x t, t) - deriv G (Lnull) ≠ 0`. -/
theorem gaugeReduction_eulerLagrange1D_eq_zero_iff
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {Φ : ℝ × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ Ω) (hΦ' : ∀ p ∈ Ω, partialFst Φ p ≠ 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hW_sub : ∀ p ∈ W, (p.2.1, p.2.2) ∈ Ω)
    {F G : ℝ → ℝ} {lam₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t))
    (hG : ContDiffAt ℝ 2 G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t))
    (h_lam : ∀ p ∈ W,
      gaugeQuotientQ Φ p.1 p.2.1 p.2.2 * deriv F (TauCeti.totalTimeDeriv Φ p.1 p.2.1 p.2.2) +
        gaugeInvDerivR Φ p.1 p.2.1 p.2.2 * deriv G (TauCeti.totalTimeDeriv Φ p.1 p.2.1 p.2.2) =
        lam₀)
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hL_ne : TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t ≠ 0)
    (h_denom : lam₀ * partialFst Φ (x t, t) -
      deriv G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t) ≠ 0) :
    TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, q, s) ↦ gaugeQuotientQ Φ v q s)
        (fun (v, q, s) ↦ gaugeInvDerivR Φ v q s) 0
        (fun (v, q, s) ↦ TauCeti.totalTimeDeriv Φ v q s) F G 0) x t = 0 ↔
      deriv (deriv x) t +
        partialFst (partialFst Φ) (x t, t) / partialFst Φ (x t, t) * deriv x t ^ 2 +
        2 * (partialFst (partialSnd Φ) (x t, t) / partialFst Φ (x t, t)) * deriv x t +
        partialFst (partialFst Φ) (x t, t) / partialFst Φ (x t, t) ^ 3 *
          (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t /
            (lam₀ * partialFst Φ (x t, t) -
              deriv G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t))) *
          G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t) +
        (partialSnd Φ (x t, t) * partialFst (partialFst Φ) (x t, t) -
            partialFst (partialSnd Φ) (x t, t) * partialFst Φ (x t, t)) /
          partialFst Φ (x t, t) ^ 3 *
          (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t /
            (lam₀ * partialFst Φ (x t, t) -
              deriv G (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t))) *
          F (TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t) +
        partialSnd (partialSnd Φ) (x t, t) / partialFst Φ (x t, t) = 0 := by
  have hxt : (x t, t) ∈ Ω := hW_sub (deriv x t, x t, t) ht
  have hΦ2 : ContDiffOn ℝ 2 Φ Ω := hΦ.of_le (by norm_num)
  have hΦ'ne : partialFst Φ (x t, t) ≠ 0 := hΦ' _ hxt
  have hdL := (TauCeti.hasDerivAt_totalTimeDeriv_eq hΩ hΦ2 hx hxt).deriv
  have hsymm := partialFst_partialSnd_eq_partialSnd_partialFst hΩ hΦ2 hxt
  rw [gaugeReduction_eulerLagrange1D hΩ hΦ hΦ' hW hW_sub hF hG h_lam hx ht hL_ne, hdL, ← hsymm]
  set L₀ := TauCeti.totalTimeDeriv Φ (deriv x t) (x t) t
  set D := lam₀ * partialFst Φ (x t, t) - deriv G L₀
  set E := partialFst (partialFst Φ) (x t, t) / partialFst Φ (x t, t) ^ 2 * G L₀ +
      D / L₀ * (partialFst Φ (x t, t) * deriv (deriv x) t +
        (partialFst (partialFst Φ) (x t, t) * deriv x t +
          2 * partialFst (partialSnd Φ) (x t, t)) * deriv x t +
        partialSnd (partialSnd Φ) (x t, t)) +
      (partialSnd Φ (x t, t) * partialFst (partialFst Φ) (x t, t) -
        partialFst (partialSnd Φ) (x t, t) * partialFst Φ (x t, t)) /
        partialFst Φ (x t, t) ^ 2 * F L₀
  have hfac : L₀ / (partialFst Φ (x t, t) * D) ≠ 0 := div_ne_zero hL_ne (mul_ne_zero hΦ'ne h_denom)
  have hid : L₀ / (partialFst Φ (x t, t) * D) * E =
      deriv (deriv x) t +
        partialFst (partialFst Φ) (x t, t) / partialFst Φ (x t, t) * deriv x t ^ 2 +
        2 * (partialFst (partialSnd Φ) (x t, t) / partialFst Φ (x t, t)) * deriv x t +
        partialFst (partialFst Φ) (x t, t) / partialFst Φ (x t, t) ^ 3 * (L₀ / D) * G L₀ +
        (partialSnd Φ (x t, t) * partialFst (partialFst Φ) (x t, t) -
            partialFst (partialSnd Φ) (x t, t) * partialFst Φ (x t, t)) /
          partialFst Φ (x t, t) ^ 3 * (L₀ / D) * F L₀ +
        partialSnd (partialSnd Φ) (x t, t) / partialFst Φ (x t, t) := by
    dsimp only [E]; field_simp; ring
  rw [← hid]; exact (mul_eq_zero_iff_left hfac).symm

end GaugeReduction

/-! ### 5. Oscillator Reduction, `G`-Equation, and Erratum 3 -/

section OscillatorAndGEquation

/-- Time-independent oscillator equation of motion equivalence obtained by specializing
`gaugeReduction_eulerLagrange1D_eq_zero_iff` to `Φ(q, s) = Φ₀ q` and `lam₀ = 0`. -/
theorem timeIndep_eomOscillator_iff
    {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 3 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hW_sub : ∀ p ∈ W, p.2.1 ∈ I)
    {F G : ℝ → ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (deriv Φ₀ (x t) * deriv x t))
    (hG : ContDiffAt ℝ 2 G (deriv Φ₀ (x t) * deriv x t))
    (h_lam : ∀ p ∈ W, p.1 * deriv F (deriv Φ₀ p.2.1 * p.1) +
        (deriv Φ₀ p.2.1)⁻¹ * deriv G (deriv Φ₀ p.2.1 * p.1) = 0)
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hL_ne : deriv Φ₀ (x t) * deriv x t ≠ 0)
    (hG'_ne : deriv G (deriv Φ₀ (x t) * deriv x t) ≠ 0) :
    TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, _, _) ↦ v) (fun (_, q, _) ↦ (deriv Φ₀ q)⁻¹)
        0 (fun (v, q, _) ↦ deriv Φ₀ q * v) F G 0) x t = 0 ↔
      deriv (deriv x) t + deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) * deriv x t ^ 2 -
        deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3 *
          (deriv Φ₀ (x t) * deriv x t / deriv G (deriv Φ₀ (x t) * deriv x t) *
            G (deriv Φ₀ (x t) * deriv x t)) = 0 := by
  have hmain := gaugeReduction_eulerLagrange1D_eq_zero_iff (F := F) (G := G) (lam₀ := 0)
    (hI.prod isOpen_univ) (timeIndep_contDiff hΦ₀) (timeIndep_partialFst_ne hΦ₀') hW
    (fun p hp ↦ ⟨hW_sub p hp, Set.mem_univ _⟩)
    (by rwa [timeIndep_totalTimeDeriv_eq]) (by rwa [timeIndep_totalTimeDeriv_eq])
    (fun p hp ↦ by simpa [timeIndep_totalTimeDeriv_eq] using h_lam p hp)
    hx ht (by rwa [timeIndep_totalTimeDeriv_eq])
    (by rw [timeIndep_totalTimeDeriv_eq, zero_mul, zero_sub]; exact neg_ne_zero.mpr hG'_ne)
  rw [timeIndep_nonStandardLagrangian_eq] at hmain
  rw [hmain]
  have hsnd : partialSnd (fun p : ℝ × ℝ ↦ Φ₀ p.1) = fun _ ↦ 0 := funext fun _ ↦ by simp
  have hp12 : partialFst (partialSnd (fun p : ℝ × ℝ ↦ Φ₀ p.1)) (x t, t) = 0 := by
    rw [hsnd, partialFst_const]
  have hp22 : partialSnd (partialSnd (fun p : ℝ × ℝ ↦ Φ₀ p.1)) (x t, t) = 0 := by
    rw [hsnd, partialSnd_const]
  rw [timeIndep_partialFst_partialFst, hp12, hp22, partialFst_comp_fst, partialSnd_comp_fst]
  simp only [timeIndep_totalTimeDeriv_eq]; ring_nf

/-- Ansatz reduction for the time-independent oscillator equation: when `σ = 1` or `σ = -1`, if
`deriv G u = u / (u ^ 2 + σ) * G u` with `deriv G u ≠ 0` and `u ^ 2 + σ ≠ 0` at
`u = Φ₀'(x t) * x' t`, then the ansatz identity holds, the Euler–Lagrange equation reduces to
`x'' t - σ * Φ₀''(x t) / Φ₀'(x t) ^ 3 = 0`, and imposing
`Φ₀''(x t) + σ * γ₀ * f (x t) * Φ₀'(x t) ^ 3 = 0` recovers `x'' t + γ₀ * f (x t) = 0`. -/
theorem oscillator_ansatz_reduction
    {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 3 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hW_sub : ∀ p ∈ W, p.2.1 ∈ I)
    {F G f : ℝ → ℝ} {σ γ₀ : ℝ} {x : ℝ → ℝ} {t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hF : ContDiffAt ℝ 2 F (deriv Φ₀ (x t) * deriv x t))
    (hG : ContDiffAt ℝ 2 G (deriv Φ₀ (x t) * deriv x t))
    (h_lam : ∀ p ∈ W, p.1 * deriv F (deriv Φ₀ p.2.1 * p.1) +
        (deriv Φ₀ p.2.1)⁻¹ * deriv G (deriv Φ₀ p.2.1 * p.1) = 0)
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hL_ne : deriv Φ₀ (x t) * deriv x t ≠ 0)
    (hG'_ne : deriv G (deriv Φ₀ (x t) * deriv x t) ≠ 0)
    (hsq_ne : (deriv Φ₀ (x t) * deriv x t) ^ 2 + σ ≠ 0)
    (hG_ode : deriv G (deriv Φ₀ (x t) * deriv x t) =
      (deriv Φ₀ (x t) * deriv x t) / ((deriv Φ₀ (x t) * deriv x t) ^ 2 + σ) *
        G (deriv Φ₀ (x t) * deriv x t))
    (h_gauge : deriv (deriv Φ₀) (x t) + σ * γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3 = 0) :
    deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3 *
        (deriv Φ₀ (x t) * deriv x t / deriv G (deriv Φ₀ (x t) * deriv x t) *
          G (deriv Φ₀ (x t) * deriv x t)) =
      σ * (deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3) +
        deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) * deriv x t ^ 2 ∧
    (TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, _, _) ↦ v) (fun (_, q, _) ↦ (deriv Φ₀ q)⁻¹)
        0 (fun (v, q, _) ↦ deriv Φ₀ q * v) F G 0) x t = 0 ↔
      deriv (deriv x) t - σ * (deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3) = 0) ∧
    (TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, _, _) ↦ v) (fun (_, q, _) ↦ (deriv Φ₀ q)⁻¹)
        0 (fun (v, q, _) ↦ deriv Φ₀ q * v) F G 0) x t = 0 ↔
      deriv (deriv x) t + γ₀ * f (x t) = 0) := by
  have hΦ'ne : deriv Φ₀ (x t) ≠ 0 := hΦ₀' (x t) (hW_sub _ ht)
  have hx'_ne : deriv x t ≠ 0 := right_ne_zero_of_mul hL_ne
  have hG_ne : G (deriv Φ₀ (x t) * deriv x t) ≠ 0 := fun hz ↦ by
    rw [hz, mul_zero] at hG_ode; exact hG'_ne hG_ode
  have hansatz : deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3 *
      (deriv Φ₀ (x t) * deriv x t / deriv G (deriv Φ₀ (x t) * deriv x t) *
        G (deriv Φ₀ (x t) * deriv x t)) =
      σ * (deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3) +
        deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) * deriv x t ^ 2 := by
    rw [hG_ode]; field_simp; ring
  have hiff1 := timeIndep_eomOscillator_iff hI hΦ₀ hΦ₀' hW hW_sub hF hG h_lam hx ht hL_ne hG'_ne
  rw [hansatz, show ∀ a b c : ℝ, a + b - (c + b) = a - c by intros; ring] at hiff1
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hg : deriv (deriv Φ₀) (x t) / deriv Φ₀ (x t) ^ 3 = -(σ * γ₀ * f (x t)) := by
    have h0 : deriv (deriv Φ₀) (x t) = -(σ * γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3) := by linarith
    rw [h0]; field_simp
  have hiff2 : TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, _, _) ↦ v) (fun (_, q, _) ↦ (deriv Φ₀ q)⁻¹)
        0 (fun (v, q, _) ↦ deriv Φ₀ q * v) F G 0) x t = 0 ↔
      deriv (deriv x) t + γ₀ * f (x t) = 0 := by
    rw [hiff1, hg]
    have heq : deriv (deriv x) t - σ * -(σ * γ₀ * f (x t)) = deriv (deriv x) t + γ₀ * f (x t) := by
      calc deriv (deriv x) t - σ * -(σ * γ₀ * f (x t))
          = deriv (deriv x) t + (σ * σ) * (γ₀ * f (x t)) := by ring
        _ = deriv (deriv x) t + γ₀ * f (x t) := by rw [hσ2, one_mul]
    rw [heq]
  exact ⟨hansatz, hiff1, hiff2⟩

/-- Specialization of `oscillator_ansatz_reduction` to the `+1` branch (`σ = 1`). -/
theorem oscillator_ansatz_reduction_pos
    {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 3 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hW_sub : ∀ p ∈ W, p.2.1 ∈ I)
    {F G f : ℝ → ℝ} {γ₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (deriv Φ₀ (x t) * deriv x t))
    (hG : ContDiffAt ℝ 2 G (deriv Φ₀ (x t) * deriv x t))
    (h_lam : ∀ p ∈ W, p.1 * deriv F (deriv Φ₀ p.2.1 * p.1) +
        (deriv Φ₀ p.2.1)⁻¹ * deriv G (deriv Φ₀ p.2.1 * p.1) = 0)
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hL_ne : deriv Φ₀ (x t) * deriv x t ≠ 0)
    (hG'_ne : deriv G (deriv Φ₀ (x t) * deriv x t) ≠ 0)
    (hG_ode : deriv G (deriv Φ₀ (x t) * deriv x t) =
      (deriv Φ₀ (x t) * deriv x t) / ((deriv Φ₀ (x t) * deriv x t) ^ 2 + 1) *
        G (deriv Φ₀ (x t) * deriv x t))
    (h_gauge : deriv (deriv Φ₀) (x t) + γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3 = 0) :
    TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, _, _) ↦ v) (fun (_, q, _) ↦ (deriv Φ₀ q)⁻¹)
        0 (fun (v, q, _) ↦ deriv Φ₀ q * v) F G 0) x t = 0 ↔
      deriv (deriv x) t + γ₀ * f (x t) = 0 :=
  (oscillator_ansatz_reduction hI hΦ₀ hΦ₀' hW hW_sub (σ := 1) (Or.inl rfl) hF hG h_lam hx ht
    hL_ne hG'_ne (by positivity) hG_ode (by simpa using h_gauge)).2.2

/-- Specialization of `oscillator_ansatz_reduction` to the `-1` branch (`σ = -1`). -/
theorem oscillator_ansatz_reduction_neg
    {I : Set ℝ} (hI : IsOpen I)
    {Φ₀ : ℝ → ℝ} (hΦ₀ : ContDiffOn ℝ 3 Φ₀ I) (hΦ₀' : ∀ q ∈ I, deriv Φ₀ q ≠ 0)
    {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W) (hW_sub : ∀ p ∈ W, p.2.1 ∈ I)
    {F G f : ℝ → ℝ} {γ₀ : ℝ} {x : ℝ → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 F (deriv Φ₀ (x t) * deriv x t))
    (hG : ContDiffAt ℝ 2 G (deriv Φ₀ (x t) * deriv x t))
    (h_lam : ∀ p ∈ W, p.1 * deriv F (deriv Φ₀ p.2.1 * p.1) +
        (deriv Φ₀ p.2.1)⁻¹ * deriv G (deriv Φ₀ p.2.1 * p.1) = 0)
    (hx : ContDiffAt ℝ 2 x t) (ht : (deriv x t, x t, t) ∈ W)
    (hL_ne : deriv Φ₀ (x t) * deriv x t ≠ 0)
    (hG'_ne : deriv G (deriv Φ₀ (x t) * deriv x t) ≠ 0)
    (hsq_ne : (deriv Φ₀ (x t) * deriv x t) ^ 2 - 1 ≠ 0)
    (hG_ode : deriv G (deriv Φ₀ (x t) * deriv x t) =
      (deriv Φ₀ (x t) * deriv x t) / ((deriv Φ₀ (x t) * deriv x t) ^ 2 - 1) *
        G (deriv Φ₀ (x t) * deriv x t))
    (h_gauge : deriv (deriv Φ₀) (x t) - γ₀ * f (x t) * deriv Φ₀ (x t) ^ 3 = 0) :
    TauCeti.eulerLagrange1D
      (nonStandardLagrangian (fun (v, _, _) ↦ v) (fun (_, q, _) ↦ (deriv Φ₀ q)⁻¹)
        0 (fun (v, q, _) ↦ deriv Φ₀ q * v) F G 0) x t = 0 ↔
      deriv (deriv x) t + γ₀ * f (x t) = 0 :=
  (oscillator_ansatz_reduction hI hΦ₀ hΦ₀' hW hW_sub (σ := -1) (Or.inr rfl) hF hG h_lam hx ht
    hL_ne hG'_ne (by simpa [sub_eq_add_neg] using hsq_ne)
    (by simpa [sub_eq_add_neg] using hG_ode)
    (by simpa [sub_eq_add_neg] using h_gauge)).2.2

private lemma hasDerivAt_sqrt_one_add_sq (u : ℝ) :
    HasDerivAt (fun y ↦ Real.sqrt (1 + y ^ 2)) (u / Real.sqrt (1 + u ^ 2)) u := by
  have h1 : HasDerivAt (fun y ↦ 1 + y ^ 2) (2 * u) u := by
    simpa [pow_one] using (hasDerivAt_pow 2 u).const_add 1
  refine (h1.sqrt (by positivity)).congr_deriv ?_
  have hSne : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  field_simp

private lemma hasDerivAt_sqrt_sq_sub_one {u : ℝ} (hu : 1 < |u|) :
    HasDerivAt (fun y ↦ Real.sqrt (y ^ 2 - 1)) (u / Real.sqrt (u ^ 2 - 1)) u := by
  have hpos : 0 < u ^ 2 - 1 := by nlinarith [sq_abs u]
  have h1 : HasDerivAt (fun y ↦ y ^ 2 - 1) (2 * u) u := by
    simpa [pow_one] using (hasDerivAt_pow 2 u).sub_const 1
  refine (h1.sqrt hpos.ne').congr_deriv ?_
  have hSne : Real.sqrt (u ^ 2 - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  field_simp

private lemma erratum_G_additive_const_fails_aux {u c₀ d : ℝ} (hu : u ≠ 0) (hc₀ : c₀ ≠ 0)
    (hd : 0 < d) (heq : u / Real.sqrt d = u / d * (Real.sqrt d + c₀)) : False := by
  have hSne : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.mpr hd
  have hmul : u * d = u * (Real.sqrt d ^ 2 + c₀ * Real.sqrt d) := by
    calc
      u * d = u / Real.sqrt d * (Real.sqrt d * d) := by field_simp
      _ = u / d * (Real.sqrt d + c₀) * (Real.sqrt d * d) := by rw [heq]
      _ = u * (Real.sqrt d ^ 2 + c₀ * Real.sqrt d) := by field_simp
  rw [Real.sq_sqrt hd.le] at hmul
  have huc : u * c₀ * Real.sqrt d = 0 := by linarith
  rcases mul_eq_zero.mp huc with huc0 | hS0
  · exact (mul_eq_zero.mp huc0).elim hu hc₀
  · exact hSne hS0

/-- Counterexample for the `+1` branch: `y ↦ √(1 + y^2) + c₀` fails the linear ODE
`deriv G u = u / (u ^ 2 + 1) * G u` for every `c₀ ≠ 0` and every `u ≠ 0`. -/
theorem erratum_G_additive_const_plus_fails {c₀ u : ℝ} (hc₀ : c₀ ≠ 0) (hu : u ≠ 0) :
    deriv (fun y ↦ Real.sqrt (1 + y ^ 2) + c₀) u ≠
      u / (u ^ 2 + 1) * (Real.sqrt (1 + u ^ 2) + c₀) := by
  rw [((hasDerivAt_sqrt_one_add_sq u).add_const c₀).deriv]
  intro heq
  rw [add_comm (u ^ 2) 1] at heq
  exact erratum_G_additive_const_fails_aux hu hc₀ (by positivity) heq

/-- Concrete counterexample for `erratum_G_additive_const_plus_fails` at `c₀ = 1, u = 1`. -/
theorem erratum_G_additive_const_plus_witness :
    deriv (fun y ↦ Real.sqrt (1 + y ^ 2) + 1) 1 ≠
      1 / (1 ^ 2 + 1) * (Real.sqrt (1 + 1 ^ 2) + 1) :=
  erratum_G_additive_const_plus_fails one_ne_zero one_ne_zero

/-- Counterexample for the `-1` branch: `y ↦ √(y^2 - 1) + c₀` fails the linear ODE
`deriv G u = u / (u ^ 2 - 1) * G u` for every `c₀ ≠ 0` and every `1 < |u|`. -/
theorem erratum_G_additive_const_minus_fails {c₀ u : ℝ} (hc₀ : c₀ ≠ 0) (hu : 1 < |u|) :
    deriv (fun y ↦ Real.sqrt (y ^ 2 - 1) + c₀) u ≠
      u / (u ^ 2 - 1) * (Real.sqrt (u ^ 2 - 1) + c₀) := by
  rw [((hasDerivAt_sqrt_sq_sub_one hu).add_const c₀).deriv]
  intro heq
  exact erratum_G_additive_const_fails_aux (fun hz ↦ by rw [hz, abs_zero] at hu; linarith)
    hc₀ (by nlinarith [sq_abs u]) heq

/-- Concrete counterexamples for `erratum_G_additive_const_minus_fails` at `c₀ = 1, u = 2` and at
the negative argument `u = -2`, confirming that `1 < |u|` includes negative values. -/
theorem erratum_G_additive_const_minus_witness :
    deriv (fun y ↦ Real.sqrt (y ^ 2 - 1) + 1) 2 ≠
      2 / (2 ^ 2 - 1) * (Real.sqrt (2 ^ 2 - 1) + 1) ∧
    deriv (fun y ↦ Real.sqrt (y ^ 2 - 1) + 1) (-2) ≠
      (-2) / ((-2) ^ 2 - 1) * (Real.sqrt ((-2) ^ 2 - 1) + 1) :=
  ⟨erratum_G_additive_const_minus_fails one_ne_zero (by norm_num),
    erratum_G_additive_const_minus_fails one_ne_zero (by norm_num)⟩

/-- Repaired general solution on the `+1` branch: for every `c₀ : ℝ`, `y ↦ c₀ * √(1 + y^2)`
satisfies `deriv G u = u / (u ^ 2 + 1) * G u` for all `u : ℝ`. -/
theorem repaired_G_mul_const_plus (c₀ u : ℝ) :
    deriv (fun y ↦ c₀ * Real.sqrt (1 + y ^ 2)) u =
      u / (u ^ 2 + 1) * (c₀ * Real.sqrt (1 + u ^ 2)) := by
  rw [((hasDerivAt_sqrt_one_add_sq u).const_mul c₀).deriv]
  have h1 : 0 < 1 + u ^ 2 := by positivity
  have hSne : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  field_simp; rw [Real.sq_sqrt h1.le]; ring

/-- Repaired general solution on the `-1` branch: for every `c₀ : ℝ` and every `u` with
`1 < |u|` (positive or negative), `y ↦ c₀ * √(y^2 - 1)` satisfies
`deriv G u = u / (u ^ 2 - 1) * G u`. -/
theorem repaired_G_mul_const_minus (c₀ : ℝ) {u : ℝ} (hu : 1 < |u|) :
    deriv (fun y ↦ c₀ * Real.sqrt (y ^ 2 - 1)) u =
      u / (u ^ 2 - 1) * (c₀ * Real.sqrt (u ^ 2 - 1)) := by
  rw [((hasDerivAt_sqrt_sq_sub_one hu).const_mul c₀).deriv]
  have h1 : 0 < u ^ 2 - 1 := by nlinarith [sq_abs u]
  have hSne : Real.sqrt (u ^ 2 - 1) ≠ 0 := Real.sqrt_ne_zero'.mpr h1
  field_simp; rw [Real.sq_sqrt h1.le]

/-- Global uniqueness on `ℝ` for the `+1` branch: any differentiable function `G : ℝ → ℝ`
solving `deriv G u = u / (1 + u ^ 2) * G u` everywhere satisfies `G u = G 0 * √(1 + u^2)`. -/
theorem eq_mul_sqrt_one_add_sq_of_G_ode {G : ℝ → ℝ} (hG : Differentiable ℝ G)
    (hode : ∀ u : ℝ, deriv G u = u / (1 + u ^ 2) * G u) (u : ℝ) :
    G u = G 0 * Real.sqrt (1 + u ^ 2) := by
  let q : ℝ → ℝ := fun y ↦ G y / Real.sqrt (1 + y ^ 2)
  have hqd : ∀ y : ℝ, deriv q y = 0 := fun y ↦ by
    have hpos : 0 < 1 + y ^ 2 := by positivity
    have hSne : Real.sqrt (1 + y ^ 2) ≠ 0 := by positivity
    rw [((hG y).hasDerivAt.fun_div (hasDerivAt_sqrt_one_add_sq y) hSne).deriv, hode y]
    field_simp; rw [Real.sq_sqrt hpos.le]; ring
  have hdiff_q : Differentiable ℝ q := fun y ↦
    (hG y).div (hasDerivAt_sqrt_one_add_sq y).differentiableAt (by positivity)
  have hconst := is_const_of_deriv_eq_zero hdiff_q hqd u 0
  have hSne : Real.sqrt (1 + u ^ 2) ≠ 0 := by positivity
  simp only [q, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
    div_one] at hconst
  exact (div_eq_iff hSne).mp hconst

/-- Compatibility of the harmonic pair `F u = Real.arsinh u + c` and `G u = -√(1 + u^2)` with
the zero-constant constraint `Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = 0` whenever
`Q p = R p * Lnull p`. -/
theorem arsinh_neg_sqrt_satisfies_constraint
    {Q R Lnull : ℝ × ℝ × ℝ → ℝ} (c : ℝ) {p : ℝ × ℝ × ℝ} (hQ : Q p = R p * Lnull p) :
    Q p * deriv (fun u ↦ Real.arsinh u + c) (Lnull p) +
      R p * deriv (fun u ↦ -Real.sqrt (1 + u ^ 2)) (Lnull p) = 0 := by
  have hF : deriv (fun u ↦ Real.arsinh u + c) (Lnull p) = (Real.sqrt (1 + Lnull p ^ 2))⁻¹ :=
    ((Real.hasDerivAt_arsinh (Lnull p)).add_const c).deriv
  have hG : deriv (fun u ↦ -Real.sqrt (1 + u ^ 2)) (Lnull p) =
      -(Lnull p / Real.sqrt (1 + Lnull p ^ 2)) :=
    (hasDerivAt_sqrt_one_add_sq (Lnull p)).fun_neg.deriv
  rw [hQ, hF, hG]; ring

/-- Integral construction of the gauge derivative: for a continuous function `f` on an open
interval `I` containing `x₀`, if `D x := c₁ + 2 * γ₀ * ∫ xi in x₀..x, f xi` stays strictly
positive on `I`, then `ψ x := (√(D x))⁻¹` is `C¹` on `I` and solves
`deriv ψ x + γ₀ * f x * ψ x ^ 3 = 0` at every `x ∈ I`. -/
theorem gaugeDeriv_of_integral_pos_solves_ode
    {I : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I)
    {f : ℝ → ℝ} (hf : ContinuousOn f I) {x₀ c₁ γ₀ : ℝ} (hx₀ : x₀ ∈ I)
    (hD_pos : ∀ x ∈ I, 0 < c₁ + 2 * γ₀ * ∫ xi in x₀..x, f xi) :
    ContDiffOn ℝ 1 (fun x ↦ (Real.sqrt (c₁ + 2 * γ₀ * ∫ xi in x₀..x, f xi))⁻¹) I ∧
    ∀ x ∈ I,
      deriv (fun y ↦ (Real.sqrt (c₁ + 2 * γ₀ * ∫ xi in x₀..y, f xi))⁻¹) x +
        γ₀ * f x * ((Real.sqrt (c₁ + 2 * γ₀ * ∫ xi in x₀..x, f xi))⁻¹) ^ 3 = 0 := by
  let D : ℝ → ℝ := fun x ↦ c₁ + 2 * γ₀ * ∫ xi in x₀..x, f xi
  have hD_deriv : ∀ x ∈ I, HasDerivAt D (2 * γ₀ * f x) x := fun x hx ↦ by
    have hint := intervalIntegral.integral_hasDerivAt_right
      ((hf.mono (hIc.ordConnected.uIcc_subset hx₀ hx)).intervalIntegrable)
      (hf.stronglyMeasurableAtFilter hI x hx) (hf.continuousAt (hI.mem_nhds hx))
    simpa [D] using (hint.const_mul (2 * γ₀)).const_add c₁
  have hD_cd : ContDiffOn ℝ 1 D I := by
    have hfderiv : ∀ x ∈ I, HasFDerivAt D ((2 * γ₀ * f x) • ContinuousLinearMap.id ℝ ℝ) x := by
      intro x hx; convert (hD_deriv x hx).hasFDerivAt using 1; ext; simp
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) + 1 : ℕ∞) by rfl,
      WithTop.coe_add, WithTop.coe_one, contDiffOn_succ_iff_fderiv_of_isOpen hI]
    refine ⟨fun x hx ↦ (hfderiv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    rw [WithTop.coe_zero, contDiffOn_zero]
    exact ((continuousOn_const.mul hf).smul continuousOn_const).congr fun x hx ↦
      (hfderiv x hx).fderiv
  refine ⟨(hD_cd.sqrt fun x hx ↦ (hD_pos x hx).ne').inv fun x hx ↦
      (Real.sqrt_pos.mpr (hD_pos x hx)).ne', ?_⟩
  intro x hx
  have hpos : 0 < D x := hD_pos x hx
  have hSne : Real.sqrt (D x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq := (hD_deriv x hx).sqrt hpos.ne'
  rw [(hsq.fun_inv hSne).deriv]
  dsimp only [D]; field_simp; ring

end OscillatorAndGEquation

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

/-- Joint intended-domain non-vacuity witness using `Φ₀ = Real.arsinh`, `f = id`,
`F = Real.arsinh`, `G = fun u ↦ -√(1 + u^2)`, `U = 0`, `lam₀ = 0`, and the harmonic trajectory
`x t = Real.cos t` at `t = Real.pi / 4`, simultaneously witnessing non-degeneracy (`Φ₀' ≠ 0`,
`Lnull ≠ 0`, `G' ≠ 0`), the repaired `G` ODE, both algebraic constraints, the Euler–Lagrange
vanishing of the non-standard Lagrangian, and the harmonic oscillator equation `x'' + x = 0`. -/
theorem nonStandardConstruction_joint_witness :
    let Φ₀ : ℝ → ℝ := Real.arsinh
    let Lnull : ℝ × ℝ × ℝ → ℝ :=
      fun (v, q, s) ↦ TauCeti.totalTimeDeriv (fun p ↦ Φ₀ p.1) v q s
    let Q : ℝ × ℝ × ℝ → ℝ := fun (v, q, s) ↦ gaugeQuotientQ (fun p ↦ Φ₀ p.1) v q s
    let R : ℝ × ℝ × ℝ → ℝ := fun (v, q, s) ↦ gaugeInvDerivR (fun p ↦ Φ₀ p.1) v q s
    let F : ℝ → ℝ := Real.arsinh
    let G : ℝ → ℝ := fun u ↦ -Real.sqrt (1 + u ^ 2)
    let t₀ : ℝ := Real.pi / 4
    let u₀ : ℝ := Lnull (deriv Real.cos t₀, Real.cos t₀, t₀)
    deriv Φ₀ (Real.cos t₀) ≠ 0 ∧ u₀ ≠ 0 ∧ deriv G u₀ ≠ 0 ∧
    deriv G u₀ = u₀ / (u₀ ^ 2 + 1) * G u₀ ∧
    (∀ p, Q p = R p * Lnull p) ∧
    (∀ p, Q p * deriv F (Lnull p) + R p * deriv G (Lnull p) = 0) ∧
    TauCeti.eulerLagrange1D (nonStandardLagrangian Q R 0 Lnull F G 0) Real.cos t₀ = 0 ∧
    deriv (deriv Real.cos) t₀ + 1 * Real.cos t₀ = 0 := by
  dsimp only
  set t₀ : ℝ := Real.pi / 4
  have hΦ₀' : ∀ q : ℝ, deriv Real.arsinh q = (Real.sqrt (1 + q ^ 2))⁻¹ := fun q ↦
    (Real.hasDerivAt_arsinh q).deriv
  have hΦ₀'_ne : ∀ q : ℝ, deriv Real.arsinh q ≠ 0 := fun q ↦ by rw [hΦ₀' q]; positivity
  have hsin_pos : 0 < Real.sin t₀ := by
    rw [show t₀ = Real.pi / 4 by rfl, Real.sin_pi_div_four]; positivity
  have hu₀_ne : TauCeti.totalTimeDeriv (fun p : ℝ × ℝ ↦ Real.arsinh p.1)
      (deriv Real.cos t₀) (Real.cos t₀) t₀ ≠ 0 := by
    rw [timeIndep_totalTimeDeriv_eq, Real.deriv_cos]
    exact mul_ne_zero (hΦ₀'_ne _) (neg_ne_zero.mpr hsin_pos.ne')
  have hG'_ne : deriv (fun y ↦ -Real.sqrt (1 + y ^ 2))
      (TauCeti.totalTimeDeriv (fun p : ℝ × ℝ ↦ Real.arsinh p.1)
        (deriv Real.cos t₀) (Real.cos t₀) t₀) ≠ 0 := by
    rw [(hasDerivAt_sqrt_one_add_sq _).fun_neg.deriv, neg_ne_zero]
    exact div_ne_zero hu₀_ne (by positivity)
  have hG_ode : ∀ u : ℝ, deriv (fun y ↦ -Real.sqrt (1 + y ^ 2)) u =
      u / (u ^ 2 + 1) * (-Real.sqrt (1 + u ^ 2)) := fun u ↦ by
    simpa [neg_mul] using repaired_G_mul_const_plus (-1) u
  have hQ_eq : ∀ p : ℝ × ℝ × ℝ,
      gaugeQuotientQ (fun p : ℝ × ℝ ↦ Real.arsinh p.1) p.1 p.2.1 p.2.2 =
        gaugeInvDerivR (fun p : ℝ × ℝ ↦ Real.arsinh p.1) p.1 p.2.1 p.2.2 *
          TauCeti.totalTimeDeriv (fun p : ℝ × ℝ ↦ Real.arsinh p.1) p.1 p.2.1 p.2.2 :=
    fun p ↦ gaugeQuotientQ_eq_gaugeInvDerivR_mul_totalTimeDeriv (by simpa using hΦ₀'_ne p.2.1)
  have hlam : ∀ p : ℝ × ℝ × ℝ,
      gaugeQuotientQ (fun p : ℝ × ℝ ↦ Real.arsinh p.1) p.1 p.2.1 p.2.2 *
          deriv Real.arsinh (TauCeti.totalTimeDeriv (fun p : ℝ × ℝ ↦ Real.arsinh p.1)
            p.1 p.2.1 p.2.2) +
        gaugeInvDerivR (fun p : ℝ × ℝ ↦ Real.arsinh p.1) p.1 p.2.1 p.2.2 *
          deriv (fun u ↦ -Real.sqrt (1 + u ^ 2))
            (TauCeti.totalTimeDeriv (fun p : ℝ × ℝ ↦ Real.arsinh p.1) p.1 p.2.1 p.2.2) = 0 :=
    fun p ↦ by
      simpa only [add_zero] using arsinh_neg_sqrt_satisfies_constraint
        (Q := fun q ↦ gaugeQuotientQ (fun p : ℝ × ℝ ↦ Real.arsinh p.1) q.1 q.2.1 q.2.2)
        (R := fun q ↦ gaugeInvDerivR (fun p : ℝ × ℝ ↦ Real.arsinh p.1) q.1 q.2.1 q.2.2)
        (Lnull := fun q ↦ TauCeti.totalTimeDeriv (fun p : ℝ × ℝ ↦ Real.arsinh p.1) q.1 q.2.1 q.2.2)
        0 (hQ_eq p)
  have hcos_dd : deriv (deriv Real.cos) t₀ + 1 * Real.cos t₀ = 0 := by
    have hd : deriv Real.cos = fun s ↦ -Real.sin s := funext fun _ ↦ Real.deriv_cos
    rw [hd, (Real.hasDerivAt_sin t₀).fun_neg.deriv]; ring
  have hΦ₀_gauge : deriv (deriv Real.arsinh) (Real.cos t₀) +
      1 * Real.cos t₀ * deriv Real.arsinh (Real.cos t₀) ^ 3 = 0 := by
    have hψ : deriv Real.arsinh = fun q ↦ (Real.sqrt (1 + q ^ 2))⁻¹ := funext hΦ₀'
    have hSne : Real.sqrt (1 + Real.cos t₀ ^ 2) ≠ 0 := by positivity
    rw [hψ, ((hasDerivAt_sqrt_one_add_sq (Real.cos t₀)).fun_inv hSne).deriv]
    field_simp; ring
  have hG_cd : ContDiffAt ℝ 2 (fun u ↦ -Real.sqrt (1 + u ^ 2))
      (deriv Real.arsinh (Real.cos t₀) * deriv Real.cos t₀) :=
    ((contDiff_const.add (contDiff_id.pow 2)).contDiffAt.sqrt (by positivity)).neg
  have hEL_eq := oscillator_ansatz_reduction_pos (F := Real.arsinh)
    (G := fun u ↦ -Real.sqrt (1 + u ^ 2)) (f := id) (γ₀ := 1) isOpen_univ
    (Real.contDiff_arsinh.contDiffOn) (fun q _ ↦ hΦ₀'_ne q) isOpen_univ (fun _ _ ↦ Set.mem_univ _)
    (Real.contDiff_arsinh.contDiffAt) hG_cd
    (fun p _ ↦ by simpa [timeIndep_totalTimeDeriv_eq] using hlam p)
    (Real.contDiff_cos.contDiffAt) (Set.mem_univ _)
    (by simpa [timeIndep_totalTimeDeriv_eq] using hu₀_ne)
    (by simpa [timeIndep_totalTimeDeriv_eq] using hG'_ne)
    (hG_ode (deriv Real.arsinh (Real.cos t₀) * deriv Real.cos t₀))
    (by simpa using hΦ₀_gauge)
  refine ⟨hΦ₀'_ne _, hu₀_ne, hG'_ne, hG_ode _, hQ_eq, hlam, ?_, hcos_dd⟩
  rw [timeIndep_nonStandardLagrangian_eq]
  exact hEL_eq.mpr hcos_dd

end JointWitness

end Papers.arxiv_2210_09105
