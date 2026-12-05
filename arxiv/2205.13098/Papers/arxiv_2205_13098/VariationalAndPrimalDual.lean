module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Wang, Peng Chen, Mert Pilanci, Wuchen
   Li, "Optimal Neural Network Approximation of Wasserstein Gradient Direction via Convex
   Optimization", arXiv:2205.13098 (v1), https://arxiv.org/abs/2205.13098. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13098.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational WGD, Squared-ReLU Calculus, Rescaled Primal, and Dual Weak Duality

Formalizes variational WGD, two-layer squared-ReLU gradient and Laplacian
formulas, rescaled primal equivalence, and weak duality for `arXiv:2205.13098v1`
(`arxiv.tex`) under standard Lean axioms.

## Main declarations

- `wgdMismatchObj`, `wgdVarObj`, `prop_wgd_var`, `prop_wgd_var_obj_eq`, `prop_wgd_var_le_iff`,
  `prop_wgd_var_inf_eq`, `prop_wgd_var_gaussian_witness`;
- `hasDerivAt_squaredRelu`, `differentiable_squaredRelu`, `hasGradientAt_twoLayerNet`,
  `gradient_twoLayerNet`, `contDiffAt_twoLayerNet`, `laplacian_twoLayerNet_left`/`_right`,
  `twoLayer_zero_weight_eq`;
- `twoLayerGrad_rescaled_eq`, `twoLayerLaplacian_rescaled_eq`, `prop_reform`, `prop_reform_left`,
  `prop_reform_right`;
- `primalDualLagrangian`, `prop_dual_gap`, `prop_dual`, `prop_dual_eq_iff`,
  `primalDualLagrangian_inf_eq_dualObj`, `primalDualLagrangian_not_bddBelow`,
  `primalSlack_feasible_iff`, `primalSlackObj_eq_wgdRepObj`.

## Source correspondence

- , ,  (`arxiv.tex:239-250, 938-963`)
- ,  (`arxiv.tex:415-429`)
- , ,
  (`arxiv.tex:432-470, 965-984`)
- , ,  (`arxiv.tex:476-493, 986-1015`)

## Formalization notes

None for the statements proved in this module. (Discrepancies in downstream relaxed-dual and
bi-dual sections are documented in `Papers/arxiv_2205_13098/README.md` under
`## Formalization Notes`.)
-/

public section

namespace Papers.arxiv_2205_13098

open Filter MeasureTheory InnerProductSpace Laplacian
open scoped BigOperators Gradient Matrix.Norms.Frobenius Topology

/-! ### Variational Formulation of WGD (`prop:wgd_var`) -/

section VariationalWGD

/-- Weighted `L²` gradient-mismatch objective (`equ:wgd`, `arxiv.tex:240`). -/
noncomputable def wgdMismatchObj {d : ℕ} (ρ π Φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ x, ‖gradient Φ x - (gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x)‖ ^ 2 * ρ x

lemma wgdMismatchObj_def {d : ℕ} (ρ π Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    wgdMismatchObj ρ π Φ = (1 / 2 : ℝ) * ∫ x,
      ‖gradient Φ x - (gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x)‖ ^ 2 * ρ x := by
  rfl

lemma wgdMismatchObj_nonneg {d : ℕ} {ρ π Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) : 0 ≤ wgdMismatchObj ρ π Φ :=
  mul_nonneg (by positivity) (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hρ x))

/-- Variational Stein/WGD objective (`equ:wgd_h`, `arxiv.tex:248`). -/
noncomputable def wgdVarObj {d : ℕ} (ρ π Φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∫ x, ‖gradient Φ x‖ ^ 2 * ρ x) + (∫ x, Laplacian.laplacian Φ x * ρ x) +
    ∫ x, inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x

lemma wgdVarObj_def {d : ℕ} (ρ π Φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    wgdVarObj ρ π Φ = (1 / 2 : ℝ) * (∫ x, ‖gradient Φ x‖ ^ 2 * ρ x) +
      (∫ x, Laplacian.laplacian Φ x * ρ x) +
      ∫ x, inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x := by rfl

private lemma inner_gradient_log_mul {d : ℕ} {ρ Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hρpos : 0 < ρ x) (hρdiff : DifferentiableAt ℝ ρ x) :
    inner ℝ (gradient (Real.log ∘ ρ) x) (gradient Φ x) * ρ x = ∑ k : Fin d,
      fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin d) ℝ k) *
        fderiv ℝ ρ x (EuclideanSpace.basisFun (Fin d) ℝ k) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← e.sum_inner_mul_inner (gradient (Real.log ∘ ρ) x) (gradient Φ x), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [inner_gradient_left, real_inner_comm, inner_gradient_left,
    ((Real.hasDerivAt_log hρpos.ne').comp_hasFDerivAt x hρdiff.hasFDerivAt).fderiv, smul_apply,
    smul_eq_mul, show (ρ x)⁻¹ * fderiv ℝ ρ x (e k) * fderiv ℝ Φ x (e k) * ρ x =
      ((ρ x)⁻¹ * ρ x) * (fderiv ℝ Φ x (e k) * fderiv ℝ ρ x (e k)) by ring,
    inv_mul_cancel₀ hρpos.ne', one_mul]

private lemma integral_inner_gradient_log_mul_eq_neg_laplacian {d : ℕ}
    {ρ Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρpos : ∀ x, 0 < ρ x) (hρ : ContDiff ℝ 1 ρ) (hΦ : ContDiff ℝ 2 Φ)
    (hIbp₁ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₂ : ∀ k, Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y
      (EuclideanSpace.basisFun (Fin d) ℝ k)) x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₃ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin d) ℝ k) *
      fderiv ℝ ρ x (EuclideanSpace.basisFun (Fin d) ℝ k))) :
    ∫ x, inner ℝ (gradient (Real.log ∘ ρ) x) (gradient Φ x) * ρ x =
      - ∫ x, Laplacian.laplacian Φ x * ρ x := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ; have hρdiff := hρ.differentiable one_ne_zero
  have hΦdiff := (hΦ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  rw [show (fun x ↦ inner ℝ (gradient (Real.log ∘ ρ) x) (gradient Φ x) * ρ x) = (fun x ↦
        ∑ k : Fin d, fderiv ℝ Φ x (e k) * fderiv ℝ ρ x (e k)) from
      funext fun x ↦ inner_gradient_log_mul (hρpos x) (hρdiff x),
    show (fun x ↦ Laplacian.laplacian Φ x * ρ x) = (fun x ↦ ∑ k : Fin d,
        fderiv ℝ (fun y ↦ fderiv ℝ Φ y (e k)) x (e k) * ρ x) from funext fun x ↦ by
      rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e (hΦdiff x), Finset.sum_mul],
    integral_finsetSum _ fun k _ ↦ hIbp₃ k, integral_finsetSum _ fun k _ ↦ hIbp₂ k,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hIbp₂ k) (hIbp₃ k) (hIbp₁ k)
    (fun x _ ↦ (hΦdiff x).clm_apply (differentiableAt_const (e k))) (fun x _ ↦ hρdiff x)

/-- **Variational formulation of WGD** (, `arxiv.tex:245-250`, proof
`arxiv.tex:938-963`): weighted gradient-mismatch equals the variational Stein objective plus the
Fisher divergence constant independent of `Φ`. -/
theorem prop_wgd_var {d : ℕ} {ρ π Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρpos : ∀ x, 0 < ρ x) (hρ : ContDiff ℝ 1 ρ) (hΦ : ContDiff ℝ 2 Φ)
    (hIntPhi : Integrable (fun x ↦ ‖gradient Φ x‖ ^ 2 * ρ x))
    (hIntPi : Integrable (fun x ↦ inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x))
    (hIntDiff : Integrable (fun x ↦
      ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x))
    (hIbp₁ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₂ : ∀ k, Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y
      (EuclideanSpace.basisFun (Fin d) ℝ k)) x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₃ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin d) ℝ k) *
      fderiv ℝ ρ x (EuclideanSpace.basisFun (Fin d) ℝ k))) :
    (1 / 2 : ℝ) * (∫ x,
        ‖gradient Φ x - (gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x)‖ ^ 2 * ρ x) =
      ((1 / 2 : ℝ) * (∫ x, ‖gradient Φ x‖ ^ 2 * ρ x) + (∫ x, Laplacian.laplacian Φ x * ρ x) +
        ∫ x, inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x) +
      (1 / 2 : ℝ) * ∫ x,
        ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x := by
  have hIntRho : Integrable (fun x ↦ inner ℝ (gradient (Real.log ∘ ρ) x) (gradient Φ x) * ρ x) :=
    (integrable_finsetSum _ fun k _ ↦ hIbp₃ k).congr (.of_forall fun x ↦
      (inner_gradient_log_mul (hρpos x) (hρ.differentiable one_ne_zero x)).symm)
  have hpt : (fun x ↦ (1 / 2 : ℝ) *
        (‖gradient Φ x - (gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x)‖ ^ 2 * ρ x)) =
      fun x ↦ (((1 / 2 : ℝ) * (‖gradient Φ x‖ ^ 2 * ρ x) +
        inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x) -
        inner ℝ (gradient (Real.log ∘ ρ) x) (gradient Φ x) * ρ x) +
        (1 / 2 : ℝ) * (‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x) := by
    ext x; rw [norm_sub_sq_real, inner_sub_right,
      real_inner_comm (gradient Φ x) (gradient (Real.log ∘ ρ) x),
      real_inner_comm (gradient Φ x) (gradient (Real.log ∘ π) x)]; ring
  have hA := hIntPhi.const_mul (1 / 2 : ℝ); have hD := hIntDiff.const_mul (1 / 2 : ℝ)
  have hAP : Integrable (fun x ↦ (1 / 2 : ℝ) * (‖gradient Φ x‖ ^ 2 * ρ x) +
      inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x) := hA.add hIntPi
  have hAPR : Integrable (fun x ↦ ((1 / 2 : ℝ) * (‖gradient Φ x‖ ^ 2 * ρ x) +
      inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x) -
      inner ℝ (gradient (Real.log ∘ ρ) x) (gradient Φ x) * ρ x) := hAP.sub hIntRho
  conv_lhs => rw [← integral_const_mul]
  rw [hpt, integral_add hAPR hD, integral_sub hAP hIntRho, integral_add hA hIntPi,
    integral_const_mul (1 / 2 : ℝ), integral_const_mul (1 / 2 : ℝ),
    integral_inner_gradient_log_mul_eq_neg_laplacian hρpos hρ hΦ hIbp₁ hIbp₂ hIbp₃]; ring

/-- Obj-bundled version of `prop_wgd_var`: `wgdMismatchObj ρ π Φ = wgdVarObj ρ π Φ + C(ρ, π)`. -/
theorem prop_wgd_var_obj_eq {d : ℕ} {ρ π Φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρpos : ∀ x, 0 < ρ x) (hρ : ContDiff ℝ 1 ρ) (hΦ : ContDiff ℝ 2 Φ)
    (hIntPhi : Integrable (fun x ↦ ‖gradient Φ x‖ ^ 2 * ρ x))
    (hIntPi : Integrable (fun x ↦ inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x))
    (hIntDiff : Integrable (fun x ↦
      ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x))
    (hIbp₁ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₂ : ∀ k, Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y
      (EuclideanSpace.basisFun (Fin d) ℝ k)) x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₃ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin d) ℝ k) *
      fderiv ℝ ρ x (EuclideanSpace.basisFun (Fin d) ℝ k))) :
    wgdMismatchObj ρ π Φ = wgdVarObj ρ π Φ + (1 / 2 : ℝ) *
      ∫ x, ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x :=
  prop_wgd_var hρpos hρ hΦ hIntPhi hIntPi hIntDiff hIbp₁ hIbp₂ hIbp₃

/-- Pointwise order equivalence between `wgdMismatchObj` and `wgdVarObj` on test functions. -/
theorem prop_wgd_var_le_iff {d : ℕ} {ρ π Φ₁ Φ₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρpos : ∀ x, 0 < ρ x) (hρ : ContDiff ℝ 1 ρ)
    (hΦ₁ : ContDiff ℝ 2 Φ₁) (hΦ₂ : ContDiff ℝ 2 Φ₂)
    (hIntPhi₁ : Integrable (fun x ↦ ‖gradient Φ₁ x‖ ^ 2 * ρ x))
    (hIntPhi₂ : Integrable (fun x ↦ ‖gradient Φ₂ x‖ ^ 2 * ρ x))
    (hIntPi₁ : Integrable (fun x ↦ inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ₁ x) * ρ x))
    (hIntPi₂ : Integrable (fun x ↦ inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ₂ x) * ρ x))
    (hIntDiff : Integrable (fun x ↦
      ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x))
    (hIbp₁₁ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ₁ x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₁₂ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ₂ x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₂₁ : ∀ k, Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ₁ y
      (EuclideanSpace.basisFun (Fin d) ℝ k)) x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₂₂ : ∀ k, Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ₂ y
      (EuclideanSpace.basisFun (Fin d) ℝ k)) x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hIbp₃₁ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ₁ x (EuclideanSpace.basisFun (Fin d) ℝ k) *
      fderiv ℝ ρ x (EuclideanSpace.basisFun (Fin d) ℝ k)))
    (hIbp₃₂ : ∀ k, Integrable (fun x ↦ fderiv ℝ Φ₂ x (EuclideanSpace.basisFun (Fin d) ℝ k) *
      fderiv ℝ ρ x (EuclideanSpace.basisFun (Fin d) ℝ k))) :
    wgdMismatchObj ρ π Φ₁ ≤ wgdMismatchObj ρ π Φ₂ ↔ wgdVarObj ρ π Φ₁ ≤ wgdVarObj ρ π Φ₂ := by
  rw [prop_wgd_var_obj_eq hρpos hρ hΦ₁ hIntPhi₁ hIntPi₁ hIntDiff hIbp₁₁ hIbp₂₁ hIbp₃₁,
    prop_wgd_var_obj_eq hρpos hρ hΦ₂ hIntPhi₂ hIntPi₂ hIntDiff hIbp₁₂ hIbp₂₂ hIbp₃₂]
  exact add_le_add_iff_right _

/-- Infimum equivalence over any nonempty hypothesis class `H` (`arxiv.tex:245-250`). -/
theorem prop_wgd_var_inf_eq {d : ℕ} {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (H : Set (EuclideanSpace ℝ (Fin d) → ℝ)) (hH : H.Nonempty)
    (hρpos : ∀ x, 0 < ρ x) (hρ : ContDiff ℝ 1 ρ)
    (hIntDiff : Integrable (fun x ↦
      ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x))
    (hH_reg : ∀ Φ ∈ H, ContDiff ℝ 2 Φ)
    (hH_phi : ∀ Φ ∈ H, Integrable (fun x ↦ ‖gradient Φ x‖ ^ 2 * ρ x))
    (hH_pi : ∀ Φ ∈ H, Integrable (fun x ↦
      inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x))
    (hH_ibp₁ : ∀ Φ ∈ H, ∀ k, Integrable (fun x ↦
      fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hH_ibp₂ : ∀ Φ ∈ H, ∀ k, Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y
      (EuclideanSpace.basisFun (Fin d) ℝ k)) x (EuclideanSpace.basisFun (Fin d) ℝ k) * ρ x))
    (hH_ibp₃ : ∀ Φ ∈ H, ∀ k, Integrable (fun x ↦ fderiv ℝ Φ x
      (EuclideanSpace.basisFun (Fin d) ℝ k) * fderiv ℝ ρ x (EuclideanSpace.basisFun (Fin d) ℝ k))) :
    sInf (wgdMismatchObj ρ π '' H) = sInf (wgdVarObj ρ π '' H) + (1 / 2 : ℝ) *
      ∫ x, ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x := by
  set C : ℝ := (1 / 2 : ℝ) *
    ∫ x, ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x
  have hshift : ∀ Φ ∈ H, wgdMismatchObj ρ π Φ = wgdVarObj ρ π Φ + C := fun Φ hΦ ↦
    prop_wgd_var_obj_eq hρpos hρ (hH_reg Φ hΦ) (hH_phi Φ hΦ) (hH_pi Φ hΦ)
      hIntDiff (hH_ibp₁ Φ hΦ) (hH_ibp₂ Φ hΦ) (hH_ibp₃ Φ hΦ)
  have hBddM : BddBelow (wgdMismatchObj ρ π '' H) :=
    ⟨0, by rintro _ ⟨Φ, _, rfl⟩; exact wgdMismatchObj_nonneg fun x ↦ (hρpos x).le⟩
  have hBddV : BddBelow (wgdVarObj ρ π '' H) := ⟨-C, by
    rintro _ ⟨Φ, hΦ, rfl⟩
    have := wgdMismatchObj_nonneg (π := π) (Φ := Φ) fun x ↦ (hρpos x).le
    rw [hshift Φ hΦ] at this; linarith⟩
  refine le_antisymm (sub_le_iff_le_add.mp (le_csInf (hH.image _) fun _ ⟨Φ, hΦ, heq⟩ ↦ ?_))
    (le_csInf (hH.image _) fun _ ⟨Φ, hΦ, heq⟩ ↦ ?_)
  · subst heq; rw [sub_le_iff_le_add, ← hshift Φ hΦ]; exact csInf_le hBddM ⟨Φ, hΦ, rfl⟩
  · subst heq; rw [hshift Φ hΦ]; exact add_le_add (csInf_le hBddV ⟨Φ, hΦ, rfl⟩) le_rfl

private noncomputable def realToEuclidOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ ↦ t)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; rw [Fin.eq_zero i]
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' t := by rw [PiLp.norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]

private lemma integrable_euclid1 {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ f (x 0)) :=
  (realToEuclidOne.symm.measurePreserving.integrable_comp_emb
    realToEuclidOne.symm.toHomeomorph.measurableEmbedding).mpr hf

/-- Joint satisfiability witness for `prop_wgd_var`: 1D Gaussians `ρ(x) = exp(-‖x‖²)`,
`π(x) = exp(-‖x‖²/2)`, and `Φ(x) = ‖x‖²` satisfy every hypothesis simultaneously. -/
theorem prop_wgd_var_gaussian_witness :
    let ρ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-‖x‖ ^ 2)
    let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2)
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
    (∀ x, 0 < ρ x) ∧ (∀ x, 0 < π x) ∧ ContDiff ℝ 1 ρ ∧ ContDiff ℝ 1 π ∧ ContDiff ℝ 2 Φ ∧
      Integrable (fun x ↦ ‖gradient Φ x‖ ^ 2 * ρ x) ∧
      Integrable (fun x ↦ inner ℝ (gradient (Real.log ∘ π) x) (gradient Φ x) * ρ x) ∧
      Integrable (fun x ↦ ‖gradient (Real.log ∘ ρ) x - gradient (Real.log ∘ π) x‖ ^ 2 * ρ x) ∧
      (∀ k, Integrable (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin 1) ℝ k) * ρ x)) ∧
      (∀ k, Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ Φ y
        (EuclideanSpace.basisFun (Fin 1) ℝ k)) x (EuclideanSpace.basisFun (Fin 1) ℝ k) * ρ x)) ∧
      (∀ k, Integrable (fun x ↦ fderiv ℝ Φ x (EuclideanSpace.basisFun (Fin 1) ℝ k) *
        fderiv ℝ ρ x (EuclideanSpace.basisFun (Fin 1) ℝ k))) := by
  intro ρ π Φ; let e0 := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have hnsq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 = (x 0) ^ 2 := fun x ↦ by
    rw [PiLp.norm_eq_of_L2]; simp [Real.sq_sqrt (sq_nonneg _)]
  have hgΦ : ∀ x, gradient Φ x = (2 : ℝ) • x := fun x ↦ by
    simpa [Φ] using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) 2 0 x
  have hgρ : ∀ x, gradient (Real.log ∘ ρ) x = (-2 : ℝ) • x := fun x ↦ by
    rw [show Real.log ∘ ρ = fun y ↦ -‖y‖ ^ 2 from funext fun y ↦ by simp [ρ, Real.log_exp]]
    simpa using TauCeti.gradient_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 1)) (-2) 0 x
  have hgπ : ∀ x, gradient (Real.log ∘ π) x = (-1 : ℝ) • x := fun x ↦ by
    rw [show Real.log ∘ π = fun y ↦ (-1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 from funext fun y ↦ by
      simp [π, Real.log_exp]; ring]; exact TauCeti.gradient_mul_norm_sq_add (-1) 0 x
  have hfdΦ : ∀ x : EuclideanSpace ℝ (Fin 1), fderiv ℝ Φ x e0 = 2 * x 0 := fun x ↦ by
    rw [← inner_gradient_left, hgΦ x, real_inner_smul_left, EuclideanSpace.inner_basisFun_real]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (2 : ℝ) • innerSL ℝ e0
  have hfd2Φ : ∀ x, fderiv ℝ (fun y ↦ fderiv ℝ Φ y e0) x e0 = 2 := fun x ↦ by
    rw [show (fun y ↦ fderiv ℝ Φ y e0) = L from funext fun y ↦ by
      rw [hfdΦ y]; dsimp only [L]; rw [smul_apply, innerSL_apply_apply, smul_eq_mul,
        real_inner_comm, EuclideanSpace.inner_basisFun_real], L.hasFDerivAt.fderiv]
    dsimp only [L]; rw [smul_apply, innerSL_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_basisFun_real]; simp [e0, EuclideanSpace.basisFun_apply]
  have hfdρ : ∀ x, fderiv ℝ ρ x e0 = (-2 * x 0) * Real.exp (-‖x‖ ^ 2) := fun x ↦ by
    rw [show ρ = fun y ↦ Real.exp (-‖y‖ ^ 2) from rfl,
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.fun_neg.exp.fderiv]
    simp only [smul_apply, neg_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      smul_eq_mul, e0, EuclideanSpace.inner_basisFun_real]; ring
  have hint : ∀ c : ℝ, Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * (x 0) ^ 2 * ρ x) :=
    fun c ↦ (integrable_euclid1 ((integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
      (by norm_num : (-1 : ℝ) < 2)).const_mul c)).congr
      (.of_forall fun x ↦ by dsimp only; simp [ρ, hnsq x, mul_assoc])
  refine ⟨fun _ ↦ Real.exp_pos _, fun _ ↦ Real.exp_pos _, ((contDiff_norm_sq ℝ).neg).exp,
    ((contDiff_norm_sq ℝ).const_smul (-(1 / 2 : ℝ))).exp, contDiff_norm_sq ℝ,
    (hint 4).congr (.of_forall fun x ↦ by
      dsimp only; rw [hgΦ x, norm_smul, Real.norm_ofNat, mul_pow, hnsq x]; ring),
    (hint (-2)).congr (.of_forall fun x ↦ by
      dsimp only; rw [hgπ x, hgΦ x, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hnsq x]; ring),
    (hint 1).congr (.of_forall fun x ↦ by
      dsimp only; rw [hgρ x, hgπ x, ← sub_smul]; norm_num [norm_smul, hnsq x]),
    fun k ↦ by rw [Fin.eq_zero k]; exact (integrable_euclid1 ((integrable_mul_exp_neg_mul_sq
      (b := 1) one_pos).const_mul 2)).congr (.of_forall fun x ↦ by
      dsimp only; rw [hfdΦ x]; simp [ρ, hnsq x]; ring),
    fun k ↦ by rw [Fin.eq_zero k]; exact (integrable_euclid1 ((integrable_exp_neg_mul_sq
      (b := 1) one_pos).const_mul 2)).congr (.of_forall fun x ↦ by
      dsimp only; rw [hfd2Φ x]; simp [ρ, hnsq x]),
    fun k ↦ by rw [Fin.eq_zero k]; exact (hint (-4)).congr (.of_forall fun x ↦ by
      dsimp only; rw [hfdΦ x, hfdρ x]; simp [ρ]; ring)⟩

end VariationalWGD

/-! ### Squared-ReLU Network Gradient and Laplacian -/

section SquaredReluCalculus

/-- `squaredRelu z = (max 0 z)^2` has derivative `squaredReluDeriv z = 2 * max 0 z` everywhere. -/
theorem hasDerivAt_squaredRelu (z : ℝ) : HasDerivAt squaredRelu (squaredReluDeriv z) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [squaredReluDeriv_of_nonpos hz.le]; exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hz) fun _ hy ↦ squaredRelu_of_nonpos hy.le)
  · rw [squaredReluDeriv_of_nonpos le_rfl, hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, squaredRelu_of_nonpos le_rfl, sub_zero, smul_zero]
    refine Asymptotics.IsBigO.trans_isLittleO (.of_bound 1 (Eventually.of_forall fun h ↦ ?_))
      (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2))
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, squaredRelu_def, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (sq_nonneg _)]; rcases le_total h 0 with hh | hh <;> simp [hh, sq_nonneg]
  · rw [squaredReluDeriv_of_nonneg hz.le]
    exact ((hasDerivAt_pow 2 z).congr_deriv (by norm_num)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hz) fun _ hy ↦ squaredRelu_of_nonneg hy.le)

/-- `squaredRelu` is differentiable everywhere on `ℝ`. -/
theorem differentiable_squaredRelu : Differentiable ℝ squaredRelu :=
  fun z ↦ (hasDerivAt_squaredRelu z).differentiableAt

/-- Exact gradient of the two-layer squared-ReLU network (`arxiv.tex:425`). -/
theorem hasGradientAt_twoLayerNet {d m : ℕ}
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (twoLayerNet W α) (twoLayerGrad W α x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, show twoLayerNet W α = fun y ↦
      ∑ i : Fin m, α i * squaredRelu (inner ℝ (W i) y) from funext (twoLayerNet_def W α)]
  refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).congr_fderiv (by rw [twoLayerGrad_def, map_sum])
  exact ((hasGradientAt_iff_hasFDerivAt.mp ((hasDerivAt_squaredRelu _).comp_hasGradientAt
    (hasGradientAt_iff_hasFDerivAt.mpr (innerSL ℝ (W i)).hasFDerivAt))).const_mul
    (α i)).congr_fderiv (by ext v; simp [smul_eq_mul]; ring)

/-- `gradient` equation corresponding to `hasGradientAt_twoLayerNet`. -/
theorem gradient_twoLayerNet {d m : ℕ}
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (twoLayerNet W α) x = twoLayerGrad W α x :=
  (hasGradientAt_twoLayerNet W α x).gradient

/-- Away from `{⟪w_i, x⟫ = 0}`, the two-layer squared-ReLU network is `C²` at `x`. -/
theorem contDiffAt_twoLayerNet {d m : ℕ}
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin m, inner ℝ (W i) x ≠ 0) :
    ContDiffAt ℝ 2 (twoLayerNet W α) x := by
  rw [show twoLayerNet W α = fun y ↦ ∑ i : Fin m, α i * squaredRelu (inner ℝ (W i) y) from
    funext (twoLayerNet_def W α)]; refine ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul ?_
  have hcont := (innerSL ℝ (W i)).continuous.continuousAt (x := x)
  rcases lt_or_gt_of_ne (hx i) with hlt | hgt
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      ((hcont.eventually (Iio_mem_nhds hlt)).mono fun _ hy ↦ squaredRelu_of_nonpos hy.le)
  · exact ((innerSL ℝ (W i)).contDiff.contDiffAt.pow 2).congr_of_eventuallyEq
      ((hcont.eventually (Ioi_mem_nhds hgt)).mono fun _ hy ↦ squaredRelu_of_nonneg hy.le)

private lemma fderiv_twoLayerNet_eq {d m : ℕ}
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    fderiv ℝ (twoLayerNet W α) = fun y ↦ ∑ i : Fin m,
      (α i * squaredReluDeriv (inner ℝ (W i) y)) • innerSL ℝ (W i) := by
  ext y v; rw [← inner_gradient_left, gradient_twoLayerNet W α y, twoLayerGrad_def, sum_apply,
    sum_inner]; exact Finset.sum_congr rfl fun i _ ↦ by simp [real_inner_smul_left]

private lemma laplacian_twoLayerNet_of_agree {d m : ℕ}
    (ψ'' : ℝ → ℝ) (hpos : ∀ z, 0 < z → ψ'' z = 2) (hneg : ∀ z, z < 0 → ψ'' z = 0)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin m, inner ℝ (W i) x ≠ 0) :
    Laplacian.laplacian (twoLayerNet W α) x = twoLayerLaplacian ψ'' W α x := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hfd : HasFDerivAt (fderiv ℝ (twoLayerNet W α)) (∑ i : Fin m,
      ((α i * ψ'' (inner ℝ (W i) x)) • innerSL ℝ (W i)).smulRight (innerSL ℝ (W i))) x := by
    rw [fderiv_twoLayerNet_eq]; refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hcont := (innerSL ℝ (W i)).continuous.continuousAt (x := x)
    rcases lt_or_gt_of_ne (hx i) with hlt | hgt
    · rw [hneg _ hlt, mul_zero, zero_smul, ContinuousLinearMap.zero_smulRight]
      exact (hasFDerivAt_const _ x).congr_of_eventuallyEq ((hcont.eventually
        (Iio_mem_nhds hlt)).mono fun _ hy ↦ by dsimp only; rw [squaredReluDeriv_of_nonpos
          (by simpa only [innerSL_apply_apply] using hy.le), mul_zero, zero_smul])
    · have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 2 * α i * inner ℝ (W i) y)
          ((2 * α i) • innerSL ℝ (W i)) x :=
        ((2 * α i) • innerSL ℝ (W i)).hasFDerivAt.congr_fderiv (by ext v; simp [mul_assoc])
      rw [hpos _ hgt, mul_comm (α i) 2]
      exact (hlin.smul_const _).congr_of_eventuallyEq ((hcont.eventually
        (Ioi_mem_nhds hgt)).mono fun y hy ↦ by dsimp only; rw [squaredReluDeriv_of_nonneg
          (by simpa only [innerSL_apply_apply] using hy.le)]; ring_nf)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply e hfd.differentiableAt]
  have hcoord : ∀ k : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ (twoLayerNet W α) y (e k)) x (e k) =
      ∑ i : Fin m, α i * ψ'' (inner ℝ (W i) x) * (inner ℝ (W i) (e k)) ^ 2 := fun k ↦ by
    rw [show (fun y ↦ fderiv ℝ (twoLayerNet W α) y (e k)) =
        ⇑(ContinuousLinearMap.apply ℝ ℝ (e k)) ∘ fderiv ℝ (twoLayerNet W α) from rfl,
      ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp x hfd).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hcoord]; rw [Finset.sum_comm, twoLayerLaplacian_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Finset.mul_sum, show ∑ k : Fin d, (inner ℝ (W i) (e k)) ^ 2 = ‖W i‖ ^ 2 by
      simpa only [real_inner_comm (e _) (W i), sq, real_inner_self_eq_norm_sq] using
        e.sum_inner_mul_inner (W i) (W i)]; ring

/-- Laplacian formula (`arxiv.tex:428`) away from `{⟪W i, x⟫ = 0}` for `ψ''(0) = 0`. -/
theorem laplacian_twoLayerNet_left {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin m, inner ℝ (W i) x ≠ 0) :
    Laplacian.laplacian (twoLayerNet W α) x = twoLayerLaplacian squaredReluSecondDerivLeft W α x :=
  laplacian_twoLayerNet_of_agree _ (fun _ ↦ squaredReluSecondDerivLeft_of_pos)
    (fun _ h ↦ squaredReluSecondDerivLeft_of_nonpos h.le) W α hx

/-- Laplacian formula (`arxiv.tex:428`) away from `{⟪W i, x⟫ = 0}` for `ψ''(0) = 2`. -/
theorem laplacian_twoLayerNet_right {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin m, inner ℝ (W i) x ≠ 0) :
    Laplacian.laplacian (twoLayerNet W α) x =
      twoLayerLaplacian squaredReluSecondDerivRight W α x :=
  laplacian_twoLayerNet_of_agree _ (fun _ h ↦ squaredReluSecondDerivRight_of_nonneg h.le)
    (fun _ ↦ squaredReluSecondDerivRight_of_neg) W α hx

/-- Zero-weight neurons (`∀ i, W i = 0`) vanish identically with gradient and Laplacian `0`. -/
theorem twoLayer_zero_weight_eq {d m : ℕ} (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (hW : ∀ i : Fin m, W i = 0) (ψ'' : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerNet W α = 0 ∧ twoLayerGrad W α x = 0 ∧
      Laplacian.laplacian (twoLayerNet W α) x = 0 ∧ twoLayerLaplacian ψ'' W α x = 0 := by
  have hnet : twoLayerNet W α = 0 := by ext y; rw [twoLayerNet_def]; simp [hW]
  refine ⟨hnet, by rw [twoLayerGrad_def]; simp [hW],
    hnet ▸ congrFun (laplacian_const (c := (0 : ℝ))) x, by rw [twoLayerLaplacian_def]; simp [hW]⟩

end SquaredReluCalculus

/-! ### Rescaled Primal Equivalence (`prop:reform`) -/

section RescaledPrimal

private lemma cubic_am_gm_ineq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 * (2 : ℝ) ^ (-(2 : ℝ) / 3) * (u ^ 2 * v) ≤ u ^ 3 + v ^ 3 := by
  let c : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3); let a : ℝ := c * u
  have ha_nn : 0 ≤ a := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hu
  have hc3 : c ^ 3 = (1 / 2 : ℝ) := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  have hc2 : c ^ 2 = (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have ha3 : 2 * a ^ 3 = u ^ 3 := by dsimp only [a]; rw [mul_pow, ← mul_assoc, hc3]; ring
  have ha2 : 3 * a ^ 2 * v = 3 * (2 : ℝ) ^ (-(2 : ℝ) / 3) * (u ^ 2 * v) := by
    dsimp only [a]; rw [mul_pow, hc2]; ring
  linarith [mul_nonneg (by linarith : 0 ≤ 2 * a + v) (sq_nonneg (a - v)),
    show 2 * a ^ 3 + v ^ 3 - 3 * a ^ 2 * v = (2 * a + v) * (a - v) ^ 2 by ring]

private lemma cubic_am_gm_eq {A : ℝ} (hA : 0 < A) :
    let r : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 9) * A ^ ((1 : ℝ) / 3)
    r ^ 3 + (r⁻¹ ^ 2 * A) ^ 3 = 3 * (2 : ℝ) ^ (-(2 : ℝ) / 3) * A := by
  intro r
  have hr3 : r ^ 3 = (2 : ℝ) ^ ((1 : ℝ) / 3) * A := by
    dsimp only [r]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul hA.le]; norm_num
  have hr6 : r ^ 6 = (2 : ℝ) ^ ((2 : ℝ) / 3) * A ^ 2 := by
    rw [show r ^ 6 = (r ^ 3) ^ 2 by ring, hr3, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have h2nd : (r⁻¹ ^ 2 * A) ^ 3 = (2 : ℝ) ^ (-(2 : ℝ) / 3) * A := by
    rw [show (r⁻¹ ^ 2 * A) ^ 3 = (r ^ 6)⁻¹ * A ^ 3 by ring, hr6, mul_inv,
      ← Real.rpow_neg (by norm_num), show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 from by ring]
    have := hA.ne'; field_simp
  have h2split : (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    have hadd : (2 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    simpa using hadd
  rw [hr3, h2nd, h2split]; ring

/-- Invariance of `twoLayerGrad` under neuronwise rescaling and zero-neuron pruning. -/
theorem twoLayerGrad_rescaled_eq {d m : ℕ}
    (W W' : Fin m → EuclideanSpace ℝ (Fin d)) (α α' : Fin m → ℝ)
    (hscale : ∀ i : Fin m,
      (W' i = 0 ∧ α' i = 0 ∧ (W i = 0 ∨ α i = 0)) ∨ (W' i = 0 ∧ W i = 0) ∨
        ∃ s : ℝ, 0 < s ∧ W' i = s⁻¹ • W i ∧ α' i = s ^ 2 * α i)
    (x : EuclideanSpace ℝ (Fin d)) : twoLayerGrad W' α' x = twoLayerGrad W α x := by
  simp only [twoLayerGrad_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hscale i with ⟨hW', hα', h0 | h0⟩ | ⟨hW', hW⟩ | ⟨s, hs, hW', hα'⟩
  · simp [hW', hα', h0]
  · simp [hW', hα', h0]
  · simp [hW', hW]
  · rw [hW', hα', real_inner_smul_left, squaredReluDeriv_smul_of_pos (inv_pos.mpr hs), smul_smul]
    congr 1; field_simp

/-- Invariance of `twoLayerLaplacian` under rescaling for positively `0`-homogeneous `ψ''`. -/
theorem twoLayerLaplacian_rescaled_eq {d m : ℕ} (ψ'' : ℝ → ℝ)
    (hψ'' : ∀ {s : ℝ}, 0 < s → ∀ z, ψ'' (s * z) = ψ'' z)
    (W W' : Fin m → EuclideanSpace ℝ (Fin d)) (α α' : Fin m → ℝ)
    (hscale : ∀ i : Fin m,
      (W' i = 0 ∧ α' i = 0 ∧ (W i = 0 ∨ α i = 0)) ∨ (W' i = 0 ∧ W i = 0) ∨
        ∃ s : ℝ, 0 < s ∧ W' i = s⁻¹ • W i ∧ α' i = s ^ 2 * α i)
    (x : EuclideanSpace ℝ (Fin d)) :
    twoLayerLaplacian ψ'' W' α' x = twoLayerLaplacian ψ'' W α x := by
  simp only [twoLayerLaplacian_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases hscale i with ⟨hW', hα', h0 | h0⟩ | ⟨hW', hW⟩ | ⟨s, hs, hW', hα'⟩
  · simp [hW', hα', h0]
  · simp [hW', hα', h0]
  · simp [hW', hW]
  · rw [hW', hα', real_inner_smul_left, hψ'' (inv_pos.mpr hs), norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hs).le]; field_simp

private lemma scaledRegParam_eq_amgm (N : ℕ) (β : ℝ) :
    scaledRegParam N β = (N : ℝ) * (β / 2) * (3 * (2 : ℝ) ^ (-(2 : ℝ) / 3)) := by
  have hpow : (2 : ℝ) ^ (-(5 : ℝ) / 3) = (2 : ℝ) ^ (-1 : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) := by
    rw [← Real.rpow_add (by norm_num)]; norm_num
  rw [scaledRegParam_def, hpow, Real.rpow_neg_one]; ring

private lemma mul_wgdRegObj_eq_of_pos {d N m : ℕ} {ψ'' : ℝ → ℝ}
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (β : ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (hN : 0 < N) :
    (N : ℝ) * wgdRegObj ψ'' x y β W α =
      (1 / 2 : ℝ) * ∑ n : Fin N, ‖twoLayerGrad W α (x n)‖ ^ 2 +
        ∑ n : Fin N, twoLayerLaplacian ψ'' W α (x n) +
        ∑ n : Fin N, inner ℝ (twoLayerGrad W α (x n)) (y n) + (N : ℝ) * (β / 2) * cubicReg W α := by
  have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; rw [wgdRegObj_def]; field_simp; ring

private lemma normalized_rescaled_witness {d m : ℕ}
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    ∃ (W' : Fin m → EuclideanSpace ℝ (Fin d)) (α' : Fin m → ℝ),
      IsRescaledFeasible W' ∧ (∀ i : Fin m, ‖W' i‖ = 1 ∨ W' i = 0 ∨ α' i = 0) ∧
      (∀ i : Fin m, |α' i| = if W i = 0 ∨ α i = 0 then 0 else ‖W i‖ ^ 2 * |α i|) ∧
      (∀ i : Fin m, (W' i = 0 ∧ α' i = 0 ∧ (W i = 0 ∨ α i = 0)) ∨ (W' i = 0 ∧ W i = 0) ∨
        ∃ s : ℝ, 0 < s ∧ W' i = s⁻¹ • W i ∧ α' i = s ^ 2 * α i) := by
  classical
  let W' : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ if W i = 0 ∨ α i = 0 then 0 else (‖W i‖)⁻¹ • W i
  let α' : Fin m → ℝ := fun i ↦ if W i = 0 ∨ α i = 0 then 0 else ‖W i‖ ^ 2 * α i
  have hnorm : ∀ i : Fin m, ‖W' i‖ = if W i = 0 ∨ α i = 0 then 0 else 1 := fun i ↦ by
    by_cases h : W i = 0 ∨ α i = 0
    · simp [W', h]
    · simp only [W', h, ↓reduceIte, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_pos_iff.mpr (not_or.mp h).1).ne'
  refine ⟨W', α', isRescaledFeasible_iff.mpr fun i ↦ by
      rw [hnorm i]; split_ifs <;> norm_num,
    fun i ↦ ?_, fun i ↦ by by_cases h : W i = 0 ∨ α i = 0 <;> simp [α', h, abs_mul], fun i ↦ ?_⟩
  · by_cases h : W i = 0 ∨ α i = 0; · exact .inr (.inl (by simp [W', h]))
    exact .inl (by simp [hnorm i, h])
  · by_cases h : W i = 0 ∨ α i = 0; · exact .inl ⟨by simp [W', h], by simp [α', h], h⟩
    exact .inr (.inr ⟨‖W i‖, norm_pos_iff.mpr (not_or.mp h).1, by simp [W', h],
      by simp [α', h]⟩)

/-- Direction 1 of `prop_reform` (`arxiv.tex:460-470`, proof `965-984`): primal to rescaled. -/
theorem prop_reform_primal_to_rescaled {d N m : ℕ} {ψ'' : ℝ → ℝ}
    (hψ'' : ∀ {s : ℝ}, 0 < s → ∀ z, ψ'' (s * z) = ψ'' z)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hN : 0 < N) (hβ : 0 ≤ β)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    ∃ (W' : Fin m → EuclideanSpace ℝ (Fin d)) (α' : Fin m → ℝ), IsRescaledFeasible W' ∧
      wgdRepObj ψ'' x y (scaledRegParam N β) W' α' ≤ (N : ℝ) * wgdRegObj ψ'' x y β W α := by
  classical
  obtain ⟨W', α', hfeas, _, habs, hscale⟩ := normalized_rescaled_witness W α
  have hreg : scaledRegParam N β * ∑ i : Fin m, |α' i| ≤ (N : ℝ) * (β / 2) * cubicReg W α := by
    rw [scaledRegParam_eq_amgm, cubicReg_def, mul_assoc ((N : ℝ) * (β / 2)), Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [habs i]; split_ifs
    · rw [mul_zero]; positivity
    · simpa [mul_assoc] using cubic_am_gm_ineq (norm_nonneg (W i)) (abs_nonneg (α i))
  refine ⟨W', α', hfeas, ?_⟩
  rw [wgdRepObj_def, mul_wgdRegObj_eq_of_pos x y β W α hN]
  simp_rw [fun n ↦ twoLayerGrad_rescaled_eq W W' α α' hscale (x n),
    fun n ↦ twoLayerLaplacian_rescaled_eq ψ'' hψ'' W W' α α' hscale (x n)]; linarith

/-- Sharp equality refinement of `prop_reform_rescaled_to_primal` when
`‖W i‖ = 1 ∨ W i = 0 ∨ α i = 0`. -/
theorem prop_reform_rescaled_to_primal_eq {d N m : ℕ} {ψ'' : ℝ → ℝ}
    (hψ'' : ∀ {s : ℝ}, 0 < s → ∀ z, ψ'' (s * z) = ψ'' z)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (β : ℝ) (hN : 0 < N)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ)
    (hunit : ∀ i : Fin m, ‖W i‖ = 1 ∨ W i = 0 ∨ α i = 0) :
    ∃ (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (α₀ : Fin m → ℝ),
      (N : ℝ) * wgdRegObj ψ'' x y β W₀ α₀ = wgdRepObj ψ'' x y (scaledRegParam N β) W α := by
  classical
  let r : Fin m → ℝ := fun i ↦ (2 : ℝ) ^ ((1 : ℝ) / 9) * |α i| ^ ((1 : ℝ) / 3)
  let c0 : Fin m → ℝ := fun i ↦ (3 * (2 : ℝ) ^ (-(2 : ℝ) / 3) * |α i|) ^ ((1 : ℝ) / 3)
  let W₀ : Fin m → EuclideanSpace ℝ (Fin d) := fun i ↦ if W i = 0 ∨ α i = 0 then 0 else r i • W i
  let α₀ : Fin m → ℝ := fun i ↦ if α i = 0 then 0 else if W i = 0 then c0 i else (r i)⁻¹ ^ 2 * α i
  have hscale : ∀ i : Fin m,
      (W₀ i = 0 ∧ α₀ i = 0 ∧ (W i = 0 ∨ α i = 0)) ∨ (W₀ i = 0 ∧ W i = 0) ∨
        ∃ s : ℝ, 0 < s ∧ W₀ i = s⁻¹ • W i ∧ α₀ i = s ^ 2 * α i := fun i ↦ by
    by_cases hα : α i = 0; · exact .inl ⟨by simp [W₀, hα], by simp [α₀, hα], .inr hα⟩
    by_cases hW : W i = 0; · exact .inr (.inl ⟨by simp [W₀, hW], hW⟩)
    exact .inr (.inr ⟨(r i)⁻¹, inv_pos.mpr (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hα) _)), by simp [W₀, hW, hα],
      by simp [α₀, hW, hα]⟩)
  have hreg : (N : ℝ) * (β / 2) * cubicReg W₀ α₀ = scaledRegParam N β * ∑ i : Fin m, |α i| := by
    rw [cubicReg_def, scaledRegParam_eq_amgm, mul_assoc ((N : ℝ) * (β / 2))]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hα : α i = 0; · simp [W₀, α₀, hα]
    by_cases hW : W i = 0
    · have hc0_nn : 0 ≤ c0 i := Real.rpow_nonneg (by positivity) _
      have hc3 : (c0 i) ^ 3 = 3 * (2 : ℝ) ^ (-(2 : ℝ) / 3) * |α i| := by
        dsimp only [c0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      simp [W₀, α₀, hW, hα, abs_of_nonneg hc0_nn, hc3]
    · have hWi1 : ‖W i‖ = 1 := (hunit i).resolve_right (not_or.mpr ⟨hW, hα⟩)
      have hri : 0 < r i := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_pos_of_pos (abs_pos.mpr hα) _)
      rw [show ‖W₀ i‖ = r i by simp [W₀, hW, hα, norm_smul, hWi1, Real.norm_of_nonneg hri.le],
        show |α₀ i| = (r i)⁻¹ ^ 2 * |α i| by
          simp [α₀, hW, hα, abs_mul, abs_inv, abs_of_nonneg hri.le]]
      exact cubic_am_gm_eq (abs_pos.mpr hα)
  refine ⟨W₀, α₀, by
    rw [mul_wgdRegObj_eq_of_pos x y β W₀ α₀ hN, wgdRepObj_def]
    simp_rw [fun n ↦ twoLayerGrad_rescaled_eq W W₀ α α₀ hscale (x n),
      fun n ↦ twoLayerLaplacian_rescaled_eq ψ'' hψ'' W W₀ α α₀ hscale (x n)]; rw [hreg]⟩

/-- Direction 2 of `prop_reform`: every rescaled feasible `(W, α)` maps to primal `(W₀, α₀)`. -/
theorem prop_reform_rescaled_to_primal {d N m : ℕ} {ψ'' : ℝ → ℝ}
    (hψ'' : ∀ {s : ℝ}, 0 < s → ∀ z, ψ'' (s * z) = ψ'' z)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hN : 0 < N) (hβ : 0 ≤ β)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (hW : IsRescaledFeasible W) :
    ∃ (W₀ : Fin m → EuclideanSpace ℝ (Fin d)) (α₀ : Fin m → ℝ),
      (N : ℝ) * wgdRegObj ψ'' x y β W₀ α₀ ≤ wgdRepObj ψ'' x y (scaledRegParam N β) W α := by
  classical
  obtain ⟨W', α', _, hunit, habs, hscale⟩ := normalized_rescaled_witness W α
  obtain ⟨W₀, α₀, heq⟩ := prop_reform_rescaled_to_primal_eq hψ'' x y β hN W' α' hunit
  refine ⟨W₀, α₀, heq.trans_le ?_⟩
  rw [wgdRepObj_def, wgdRepObj_def]
  simp_rw [fun n ↦ twoLayerGrad_rescaled_eq W W' α α' hscale (x n),
    fun n ↦ twoLayerLaplacian_rescaled_eq ψ'' hψ'' W W' α α' hscale (x n)]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (scaledRegParam_nonneg hβ))
  rw [habs i]; split_ifs
  · exact abs_nonneg _
  · exact mul_le_of_le_one_left (abs_nonneg _)
      (by have := isRescaledFeasible_iff.mp hW i; nlinarith [norm_nonneg (W i)])

/-- Boundedness-below equivalence between the original and rescaled primal problems. -/
theorem prop_reform_bddBelow_iff {d N m : ℕ} {ψ'' : ℝ → ℝ}
    (hψ'' : ∀ {s : ℝ}, 0 < s → ∀ z, ψ'' (s * z) = ψ'' z)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hN : 0 < N) (hβ : 0 ≤ β) :
    BddBelow {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      v = (N : ℝ) * wgdRegObj ψ'' x y β W α} ↔
    BddBelow {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      IsRescaledFeasible W ∧ v = wgdRepObj ψ'' x y (scaledRegParam N β) W α} := by
  constructor <;> rintro ⟨lb, hlb⟩ <;> refine ⟨lb, ?_⟩
  · rintro _ ⟨W, α, hW, rfl⟩
    obtain ⟨W₀, α₀, hle⟩ := prop_reform_rescaled_to_primal hψ'' x y hN hβ W α hW
    exact le_trans (hlb ⟨W₀, α₀, rfl⟩) hle
  · rintro _ ⟨W, α, rfl⟩
    obtain ⟨W', α', hW', hle⟩ := prop_reform_primal_to_rescaled hψ'' x y hN hβ W α
    exact le_trans (hlb ⟨W', α', hW', rfl⟩) hle

/-- **Rescaled primal equivalence** (, `arxiv.tex:460-470`, proof
`arxiv.tex:965-984`). -/
theorem prop_reform {d N m : ℕ} {ψ'' : ℝ → ℝ}
    (hψ'' : ∀ {s : ℝ}, 0 < s → ∀ z, ψ'' (s * z) = ψ'' z)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hN : 0 < N) (hβ : 0 ≤ β) :
    sInf {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      v = (N : ℝ) * wgdRegObj ψ'' x y β W α} =
    sInf {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      IsRescaledFeasible W ∧ v = wgdRepObj ψ'' x y (scaledRegParam N β) W α} := by
  by_cases hbdd : BddBelow {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      v = (N : ℝ) * wgdRegObj ψ'' x y β W α}
  · have hbddB := (prop_reform_bddBelow_iff hψ'' x y hN hβ).mp hbdd
    refine le_antisymm (le_csInf ⟨_, 0, 0, isRescaledFeasible_iff.mpr fun _ ↦ by simp, rfl⟩
      fun _ ⟨W, α, hW, hveq⟩ ↦ ?_) (le_csInf ⟨_, 0, 0, rfl⟩ fun _ ⟨W, α, hveq⟩ ↦ ?_)
    · subst hveq; obtain ⟨W₀, α₀, hle⟩ := prop_reform_rescaled_to_primal hψ'' x y hN hβ W α hW
      exact le_trans (csInf_le hbdd ⟨W₀, α₀, rfl⟩) hle
    · subst hveq; obtain ⟨W', α', hW', hle⟩ := prop_reform_primal_to_rescaled hψ'' x y hN hβ W α
      exact le_trans (csInf_le hbddB ⟨W', α', hW', rfl⟩) hle
  · rw [Real.sInf_of_not_bddBelow hbdd, Real.sInf_of_not_bddBelow
      (mt (prop_reform_bddBelow_iff hψ'' x y hN hβ).mpr hbdd)]

/-- Specialization of `prop_reform` to `squaredReluSecondDerivLeft` (`ψ''(0) = 0`). -/
theorem prop_reform_left {d N m : ℕ}
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hN : 0 < N) (hβ : 0 ≤ β) :
    sInf {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      v = (N : ℝ) * wgdRegObj squaredReluSecondDerivLeft x y β W α} =
    sInf {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      IsRescaledFeasible W ∧
        v = wgdRepObj squaredReluSecondDerivLeft x y (scaledRegParam N β) W α} :=
  prop_reform (fun hs z ↦ squaredReluSecondDerivLeft_smul_of_pos hs z) x y hN hβ

/-- Specialization of `prop_reform` to `squaredReluSecondDerivRight` (`ψ''(0) = 2`). -/
theorem prop_reform_right {d N m : ℕ}
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) {β : ℝ} (hN : 0 < N) (hβ : 0 ≤ β) :
    sInf {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      v = (N : ℝ) * wgdRegObj squaredReluSecondDerivRight x y β W α} =
    sInf {v : ℝ | ∃ (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ),
      IsRescaledFeasible W ∧
        v = wgdRepObj squaredReluSecondDerivRight x y (scaledRegParam N β) W α} :=
  prop_reform (fun hs z ↦ squaredReluSecondDerivRight_smul_of_pos hs z) x y hN hβ

end RescaledPrimal

/-! ### Lagrangian Dual Problem and Weak Duality (`prop:dual`) -/

section DualAndWeakDuality

/-- Lagrangian `L(Z, W, α, Λ)` of the slack primal `(cvx_nn:p)` (`arxiv.tex:991-994`). -/
noncomputable def primalDualLagrangian {d N m : ℕ} (ψ'' : ℝ → ℝ) (X Y : Matrix (Fin N) (Fin d) ℝ)
    (βTilde : ℝ) (Z : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) (Lam : Matrix (Fin N) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Z‖ ^ 2 +
    ∑ n : Fin N, ∑ i : Fin m, α i * ‖W i‖ ^ 2 * ψ'' (∑ j : Fin d, (W i).ofLp j * X n j) +
    ⟪Y, Z⟫_ℝ + βTilde * ∑ i : Fin m, |α i| + ∑ n : Fin N, ∑ j : Fin d,
    Lam n j * (Z n j - ∑ i : Fin m, α i * (W i).ofLp j *
      squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k))

lemma primalDualLagrangian_def {d N m : ℕ} (ψ'' : ℝ → ℝ) (X Y : Matrix (Fin N) (Fin d) ℝ)
    (βTilde : ℝ) (Z : Matrix (Fin N) (Fin d) ℝ) (W : Fin m → EuclideanSpace ℝ (Fin d))
    (α : Fin m → ℝ) (Lam : Matrix (Fin N) (Fin d) ℝ) :
    primalDualLagrangian ψ'' X Y βTilde Z W α Lam = (1 / 2 : ℝ) * ‖Z‖ ^ 2 +
      ∑ n : Fin N, ∑ i : Fin m, α i * ‖W i‖ ^ 2 * ψ'' (∑ j : Fin d, (W i).ofLp j * X n j) +
      ⟪Y, Z⟫_ℝ + βTilde * ∑ i : Fin m, |α i| + ∑ n : Fin N, ∑ j : Fin d,
      Lam n j * (Z n j - ∑ i : Fin m, α i * (W i).ofLp j *
        squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k)) := by rfl

/-- On any slack-feasible `(Z, W, α)`, the multiplier term vanishes (`L = primalSlackObj`). -/
theorem primalDualLagrangian_eq_primalSlackObj {d N m : ℕ} (ψ'' : ℝ → ℝ)
    {X Y Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ} {W : Fin m → EuclideanSpace ℝ (Fin d)}
    {α : Fin m → ℝ} (hZ : ∀ (n : Fin N) (j : Fin d), Z n j = ∑ i : Fin m, α i * (W i).ofLp j *
      squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k)) (Lam : Matrix (Fin N) (Fin d) ℝ) :
    primalDualLagrangian ψ'' X Y βTilde Z W α Lam = primalSlackObj ψ'' X Y βTilde Z W α := by
  rw [primalDualLagrangian_def, primalSlackObj_def, show ∑ n : Fin N, ∑ j : Fin d, Lam n j *
      (Z n j - ∑ i : Fin m, α i * (W i).ofLp j * squaredReluDeriv (∑ k : Fin d, X n k *
        (W i).ofLp k)) = 0 from Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hZ n j, sub_self, mul_zero], add_zero]

/-- Exact algebraic decomposition of `primalDualLagrangian` (`arxiv.tex:993-994`). -/
theorem primalDualLagrangian_eq {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ) (Z : Matrix (Fin N) (Fin d) ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) (Lam : Matrix (Fin N) (Fin d) ℝ) :
    primalDualLagrangian ψ'' X Y βTilde Z W α Lam =
      (1 / 2 : ℝ) * ‖Z + Y + Lam‖ ^ 2 + dualObj Y Lam +
        ∑ i : Fin m, (βTilde * |α i| + α i * dualConstraintTerm ψ'' X Lam (W i)) := by
  have hZ : (1 / 2 : ℝ) * ‖Z + Y + Lam‖ ^ 2 + dualObj Y Lam =
      (1 / 2 : ℝ) * ‖Z‖ ^ 2 + ⟪Y, Z⟫_ℝ + ⟪Lam, Z⟫_ℝ := by
    rw [dualObj_def, add_assoc Z Y Lam, norm_add_sq_real Z (Y + Lam), add_comm Y Lam,
      inner_add_right, real_inner_comm Z Lam, real_inner_comm Z Y]; ring
  have hLam : ∑ n : Fin N, ∑ j : Fin d, Lam n j * (Z n j - ∑ i : Fin m, α i * (W i).ofLp j *
        squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k)) =
      ⟪Lam, Z⟫_ℝ - ∑ i : Fin m, α i * ∑ n : Fin N, (∑ j : Fin d, Lam n j * (W i).ofLp j) *
        squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      ← Matrix.frobenius_real_inner_eq_sum_mul]; congr 1
    rw [Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hLap : ∑ n : Fin N, ∑ i : Fin m,
        α i * ‖W i‖ ^ 2 * ψ'' (∑ j : Fin d, (W i).ofLp j * X n j) =
      ∑ i : Fin m, α i * ∑ n : Fin N, ‖W i‖ ^ 2 * ψ'' (∑ j : Fin d, X n j * (W i).ofLp j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp_rw [mul_comm ((W i).ofLp _) (X n _), mul_assoc]
  rw [primalDualLagrangian_def, hLam, hLap, hZ, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp_rw [dualConstraintTerm_def, Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]; ring

/-- Exact duality gap identity between `primalSlackObj` and `dualObj`. -/
theorem prop_dual_gap {d N m : ℕ} (ψ'' : ℝ → ℝ)
    {X Y Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ} {Lam : Matrix (Fin N) (Fin d) ℝ}
    (hZ : ∀ (n : Fin N) (j : Fin d), Z n j = ∑ i : Fin m, α i * (W i).ofLp j *
      squaredReluDeriv (∑ k : Fin d, X n k * (W i).ofLp k)) :
    primalSlackObj ψ'' X Y βTilde Z W α - dualObj Y Lam =
      (1 / 2 : ℝ) * ‖Z + Y + Lam‖ ^ 2 +
        ∑ i : Fin m, (βTilde * |α i| + α i * dualConstraintTerm ψ'' X Lam (W i)) := by
  rw [← primalDualLagrangian_eq_primalSlackObj ψ'' hZ Lam, primalDualLagrangian_eq]; ring

private lemma abs_mul_add_abs_le_nonneg {a b βTilde : ℝ} (hb : |b| ≤ βTilde) :
    0 ≤ βTilde * |a| + a * b :=
  by linarith [(abs_le.mp (show |a * b| ≤ |a| * βTilde by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg a))).1]

/-- **Weak duality** (, `arxiv.tex:484-493`, proof `986-1015`). -/
theorem prop_dual {d N m : ℕ} (ψ'' : ℝ → ℝ)
    {X Y Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ} {Lam : Matrix (Fin N) (Fin d) ℝ}
    (hP : IsPrimalSlackFeasible X Z W α) (hD : IsDualFeasible ψ'' X βTilde Lam) :
    dualObj Y Lam ≤ primalSlackObj ψ'' X Y βTilde Z W α := by
  rw [isPrimalSlackFeasible_iff] at hP; rw [isDualFeasible_iff] at hD
  linarith [prop_dual_gap ψ'' (Y := Y) (βTilde := βTilde) (Lam := Lam) hP.1,
    mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖Z + Y + Lam‖),
    Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      abs_mul_add_abs_le_nonneg (a := α i) (hD (W i) (hP.2 i))]

/-- Specialization of `prop_dual` to `squaredReluSecondDerivLeft` (`ψ''(0) = 0`). -/
theorem prop_dual_left {d N m : ℕ}
    {X Y Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ} {Lam : Matrix (Fin N) (Fin d) ℝ}
    (hP : IsPrimalSlackFeasible X Z W α)
    (hD : IsDualFeasible squaredReluSecondDerivLeft X βTilde Lam) :
    dualObj Y Lam ≤ primalSlackObj squaredReluSecondDerivLeft X Y βTilde Z W α :=
  prop_dual squaredReluSecondDerivLeft hP hD

/-- Specialization of `prop_dual` to `squaredReluSecondDerivRight` (`ψ''(0) = 2`). -/
theorem prop_dual_right {d N m : ℕ}
    {X Y Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ} {Lam : Matrix (Fin N) (Fin d) ℝ}
    (hP : IsPrimalSlackFeasible X Z W α)
    (hD : IsDualFeasible squaredReluSecondDerivRight X βTilde Lam) :
    dualObj Y Lam ≤ primalSlackObj squaredReluSecondDerivRight X Y βTilde Z W α :=
  prop_dual squaredReluSecondDerivRight hP hD

/-- KKT optimality characterization for `(cvx_nn:p)` and `(cvx_nn:d)`. -/
theorem prop_dual_eq_iff {d N m : ℕ} (ψ'' : ℝ → ℝ)
    {X Y Z : Matrix (Fin N) (Fin d) ℝ} {βTilde : ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ} {Lam : Matrix (Fin N) (Fin d) ℝ}
    (hP : IsPrimalSlackFeasible X Z W α) (hD : IsDualFeasible ψ'' X βTilde Lam) :
    primalSlackObj ψ'' X Y βTilde Z W α = dualObj Y Lam ↔
      Z + Y + Lam = 0 ∧
        ∀ i : Fin m, βTilde * |α i| + α i * dualConstraintTerm ψ'' X Lam (W i) = 0 := by
  rw [isPrimalSlackFeasible_iff] at hP; rw [isDualFeasible_iff] at hD
  have hgap := prop_dual_gap ψ'' (Y := Y) (βTilde := βTilde) (Lam := Lam) hP.1
  have htnn : ∀ i : Fin m, 0 ≤ βTilde * |α i| + α i * dualConstraintTerm ψ'' X Lam (W i) :=
    fun i ↦ abs_mul_add_abs_le_nonneg (hD (W i) (hP.2 i))
  refine ⟨fun heq ↦ ?_, fun ⟨hZ0, hcs⟩ ↦ ?_⟩
  · have hsq := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖Z + Y + Lam‖)
    have hsnn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ htnn i
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)), fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ htnn j).mp (by linarith) i (Finset.mem_univ i)⟩
  · linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ hcs i,
      show ‖Z + Y + Lam‖ ^ 2 = 0 by rw [hZ0, norm_zero, zero_pow two_ne_zero]]

/-- Inner Lagrangian minimization (`arxiv.tex:1003`) when `|dualConstraintTerm| ≤ β̃`. -/
theorem primalDualLagrangian_inf_eq_dualObj {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (Lam : Matrix (Fin N) (Fin d) ℝ)
    (hfeas : ∀ i : Fin m, |dualConstraintTerm ψ'' X Lam (W i)| ≤ βTilde) :
    sInf {v : ℝ | ∃ (Z : Matrix (Fin N) (Fin d) ℝ) (α : Fin m → ℝ),
      v = primalDualLagrangian ψ'' X Y βTilde Z W α Lam} = dualObj Y Lam := by
  have hmem : dualObj Y Lam ∈ {v : ℝ | ∃ (Z : Matrix (Fin N) (Fin d) ℝ) (α : Fin m → ℝ),
      v = primalDualLagrangian ψ'' X Y βTilde Z W α Lam} :=
    ⟨-(Y + Lam), 0, by rw [primalDualLagrangian_eq]; simp [add_assoc]⟩
  have hlb : ∀ v ∈ {v : ℝ | ∃ (Z : Matrix (Fin N) (Fin d) ℝ) (α : Fin m → ℝ),
      v = primalDualLagrangian ψ'' X Y βTilde Z W α Lam}, dualObj Y Lam ≤ v := by
    rintro v ⟨Z, α, rfl⟩; rw [primalDualLagrangian_eq]
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) (sq_nonneg ‖Z + Y + Lam‖),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        abs_mul_add_abs_le_nonneg (a := α i) (hfeas i)]
  exact le_antisymm (csInf_le ⟨dualObj Y Lam, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb)

/-- Dual-constraint infeasibility makes the inner Lagrangian unbounded below (`arxiv.tex:1003`). -/
theorem primalDualLagrangian_not_bddBelow {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (X Y : Matrix (Fin N) (Fin d) ℝ) (βTilde : ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (Lam : Matrix (Fin N) (Fin d) ℝ)
    {i₀ : Fin m} (hviol : βTilde < |dualConstraintTerm ψ'' X Lam (W i₀)|) :
    ¬ BddBelow {v : ℝ | ∃ (Z : Matrix (Fin N) (Fin d) ℝ) (α : Fin m → ℝ),
      v = primalDualLagrangian ψ'' X Y βTilde Z W α Lam} := by
  classical
  rintro ⟨lb, hlb⟩; set c := dualConstraintTerm ψ'' X Lam (W i₀)
  let t : ℝ := (|lb - dualObj Y Lam| + 1) / (|c| - βTilde)
  let sgn : ℝ := if 0 ≤ c then -1 else 1
  let α : Fin m → ℝ := fun i ↦ if i = i₀ then sgn * t else 0
  have ht_pos : 0 < t := div_pos (by positivity) (sub_pos.mpr hviol)
  have hle := hlb ⟨-(Y + Lam), α, rfl⟩
  rw [primalDualLagrangian_eq, show -(Y + Lam) + Y + Lam = 0 by abel, norm_zero,
    zero_pow two_ne_zero, mul_zero, zero_add] at hle
  have hterm : ∑ i : Fin m, (βTilde * |α i| + α i * dualConstraintTerm ψ'' X Lam (W i)) =
      -(|c| - βTilde) * t := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [α, hi]) (by simp),
      show dualConstraintTerm ψ'' X Lam (W i₀) = c from rfl]
    dsimp only [α, sgn]; simp only [↓reduceIte]; split_ifs with hc
    · simp [abs_of_pos ht_pos, abs_of_nonneg hc]; ring
    · simp [abs_of_pos ht_pos, abs_of_neg (lt_of_not_ge hc)]; ring
  rw [hterm, neg_mul, mul_div_cancel₀ _ (sub_pos.mpr hviol).ne'] at hle
  linarith [neg_le_abs (lb - dualObj Y Lam)]

private lemma sum_sampleMatrix_mul_eq_inner {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin d)) (n : Fin N) :
    (∑ k : Fin d, sampleMatrix x n k * w.ofLp k) = inner ℝ w (x n) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [sampleMatrix_apply, RCLike.inner_apply, mul_comm]

/-- Slack primal feasibility on sample matrix `sampleMatrix x`. -/
theorem primalSlack_feasible_iff {d N m : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Matrix (Fin N) (Fin d) ℝ}
    {W : Fin m → EuclideanSpace ℝ (Fin d)} {α : Fin m → ℝ} :
    IsPrimalSlackFeasible (sampleMatrix x) Z W α ↔
      Z = primalSlack x W α ∧ IsRescaledFeasible W := by
  have hrow : ∀ n j, primalSlack x W α n j = ∑ i : Fin m, α i * (W i).ofLp j *
      squaredReluDeriv (∑ k : Fin d, sampleMatrix x n k * (W i).ofLp k) := fun n j ↦ by
    simp only [primalSlack_apply, twoLayerGrad_def, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_sampleMatrix_mul_eq_inner]; ring
  rw [isPrimalSlackFeasible_iff, isRescaledFeasible_iff]
  exact and_congr ⟨fun h ↦ by ext n j; rw [h n j, hrow], fun h n j ↦ by rw [h, hrow]⟩ .rfl

/-- Equivalence between `primalSlackObj` at `Z = primalSlack x W α` and `wgdRepObj`. -/
theorem primalSlackObj_eq_wgdRepObj {d N m : ℕ} (ψ'' : ℝ → ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) (βTilde : ℝ)
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (α : Fin m → ℝ) :
    primalSlackObj ψ'' (sampleMatrix x) (sampleMatrix y) βTilde (primalSlack x W α) W α =
      wgdRepObj ψ'' x y βTilde W α := by
  rw [primalSlackObj_def, wgdRepObj_def]
  simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    twoLayerLaplacian_def, PiLp.inner_apply, primalSlack_apply, sampleMatrix_apply,
    RCLike.inner_apply, conj_trivial, add_left_inj, add_right_inj]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    congr 2; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end DualAndWeakDuality

end Papers.arxiv_2205_13098
