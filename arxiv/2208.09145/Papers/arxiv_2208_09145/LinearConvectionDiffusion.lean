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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2208_09145.ModifiedPINN

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Enriched Two-Layer PINNs for Singularly Perturbed Linear Convection-Diffusion Equations

This module formalizes Subsection 2.1 of Gie, Hong, and Jung, *Semi-analytic PINN methods for
singularly perturbed boundary value problems* (`arXiv:2208.09145`), in Lean with standard axioms.

It develops:

1. **Singularly perturbed 1D linear convection-diffusion boundary value problem**:
   the operator $-\varepsilon u_{xx} - u_x$ (`convDiffOp`), classical $C^2([0, 1])$ Dirichlet
   solutions (`IsConvDiffSol`), uniqueness on $[0, 1]$ (`eqOn_of_isConvDiffSol`), and closed-form
   solutions for $f \equiv 1$ (`convDiffConstOneSol`) and $f(x) = \cos x$ (`convDiffCosSol`).
2. **Inflow vanishing-diffusivity limit and printed formula refutation**:
   the inflow limit problem $-u^0_x = f$ on $(0, 1)$ with $u^0(1) = 0$ (`IsConvDiffLimitSol`),
   refutation of the constant expression $\int_0^1 f(s)\,ds$ printed in `(2.3)`
   (`convDiffPaperLimitFormula`, `not_isConvDiffLimitSol_paperFormula_const_one`,
   `isConvDiffLimitSol_paperFormula_iff`), and existence, uniqueness, and trace identities for
   $u^0(x) = \int_x^1 f(s)\,ds$ (`convDiffLimitSol`, `convDiffLimitSol_zero`,
   `convDiffLimitSol_one`).
3. **Outflow boundary-layer corrector**:
   $\varphi(x) = -u^0(0) e^{-x/\varepsilon}$ (`convDiffCorrector`), smoothness, kernel property
   $-\varepsilon \varphi_{xx} - \varphi_x = 0$, outflow trace `convDiffCorrector_zero`, inflow tail
   bound `abs_convDiffCorrector_one_le`, and $O(\varepsilon^{1/2})$ $L^2(0, 1)$ norm bound.
4. **Closed-form Duhamel solution and singular perturbation $L^2(0, 1)$ convergence**:
   the exact Green/Duhamel representation `convDiffExactSol` (via `convDiffLayerIntegral`),
   classical solvability and uniqueness (`isConvDiffSol_convDiffExactSol`,
   `eqOn_convDiffExactSol_of_isConvDiffSol`), and unconditional uniform and $L^2(0, 1)$ bounds
   $\|u^\varepsilon - (u^0 + \varphi)\|_{L^2(0,1)} \le \kappa \varepsilon$ and
   $\|u^\varepsilon - u^0\|_{L^2(0,1)} \le \kappa \varepsilon^{1/2}$ for all $\varepsilon > 0$
   (`exists_convDiff_l2_convergence`, `exists_convDiffExactSol_l2_convergence`).
5. **Semi-analytic enriched two-layer PINN, analytical derivatives, and singular cancellation**:
   $\widetilde{u}(x;\theta) = (x - 1)(\hat{u}(x;\theta) - \hat{u}(0;\theta)e^{-x/\varepsilon})$
   (`enrichedConvDiffPINN`), boundary traces `enrichedConvDiffPINN_zero` and
   `enrichedConvDiffPINN_one`, AD-free derivatives (`deriv_enrichedConvDiffPINN`,
   `iteratedDeriv_two_enrichedConvDiffPINN`), singular-cancellation residual identity
   (`convDiffOp_enrichedConvDiffPINN_sub`), collocation loss (`enrichedConvDiffLoss`), and
   $\varepsilon$-uniform residual and loss boundedness on $\varepsilon \in (0, 1]$
   (`exists_uniform_bound_convDiff_enriched_residual`, `exists_uniform_bound_enrichedConvDiffLoss`).

## Main declarations

- `Papers.arxiv_2208_09145.convDiffOp`, `Papers.arxiv_2208_09145.IsConvDiffSol`,
  `Papers.arxiv_2208_09145.eqOn_of_isConvDiffSol`,
  `Papers.arxiv_2208_09145.convDiffConstOneSol`,
  `Papers.arxiv_2208_09145.convDiffConstOneSol_zero`,
  `Papers.arxiv_2208_09145.convDiffConstOneSol_one`,
  `Papers.arxiv_2208_09145.isConvDiffSol_convDiffConstOneSol`,
  `Papers.arxiv_2208_09145.convDiffCosSol`,
  `Papers.arxiv_2208_09145.isConvDiffSol_convDiffCosSol`.
- `Papers.arxiv_2208_09145.IsConvDiffLimitSol`,
  `Papers.arxiv_2208_09145.convDiffPaperLimitFormula`,
  `Papers.arxiv_2208_09145.not_isConvDiffLimitSol_paperFormula_const_one`,
  `Papers.arxiv_2208_09145.isConvDiffLimitSol_paperFormula_iff`,
  `Papers.arxiv_2208_09145.convDiffLimitSol`, `Papers.arxiv_2208_09145.convDiffLimitSol_zero`,
  `Papers.arxiv_2208_09145.convDiffLimitSol_one`,
  `Papers.arxiv_2208_09145.isConvDiffLimitSol_convDiffLimitSol`,
  `Papers.arxiv_2208_09145.eqOn_convDiffLimitSol_of_isConvDiffLimitSol`.
- `Papers.arxiv_2208_09145.convDiffCorrector`, `Papers.arxiv_2208_09145.convDiffCorrector_zero`,
  `Papers.arxiv_2208_09145.convDiffOp_convDiffCorrector_eq_zero`,
  `Papers.arxiv_2208_09145.abs_convDiffCorrector_one_le`,
  `Papers.arxiv_2208_09145.l2NormUnit_convDiffCorrector_le`.
- `Papers.arxiv_2208_09145.convDiffLayerIntegral`, `Papers.arxiv_2208_09145.convDiffExactSol`,
  `Papers.arxiv_2208_09145.convDiffExactSol_zero`,
  `Papers.arxiv_2208_09145.convDiffExactSol_one`,
  `Papers.arxiv_2208_09145.isConvDiffSol_convDiffExactSol`,
  `Papers.arxiv_2208_09145.eqOn_convDiffExactSol_of_isConvDiffSol`,
  `Papers.arxiv_2208_09145.exists_convDiff_uniform_convergence`,
  `Papers.arxiv_2208_09145.exists_convDiff_l2_convergence`,
  `Papers.arxiv_2208_09145.exists_convDiffExactSol_l2_convergence`.
- `Papers.arxiv_2208_09145.enrichedConvDiffPINN`,
  `Papers.arxiv_2208_09145.enrichedConvDiffPINN_zero`,
  `Papers.arxiv_2208_09145.enrichedConvDiffPINN_one`,
  `Papers.arxiv_2208_09145.deriv_enrichedConvDiffPINN`,
  `Papers.arxiv_2208_09145.iteratedDeriv_two_enrichedConvDiffPINN`,
  `Papers.arxiv_2208_09145.convDiffOp_enrichedConvDiffPINN_sub`,
  `Papers.arxiv_2208_09145.enrichedConvDiffLoss`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_convDiff_enriched_residual`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_enrichedConvDiffLoss`.

## Source correspondence

From `ML_GHJ22.tex` (Section 2, Subsection 2.1, lines 631–935):

- Equation `(2.1)` and Figure 2.2:
  `convDiffOp`, `IsConvDiffSol`, `eqOn_of_isConvDiffSol`, `convDiffConstOneSol`,
  `convDiffConstOneSol_zero`, `convDiffConstOneSol_one`, `isConvDiffSol_convDiffConstOneSol`,
  `convDiffCosSol`, `isConvDiffSol_convDiffCosSol`, `convDiffExactSol`, `convDiffExactSol_zero`,
  `convDiffExactSol_one`, `isConvDiffSol_convDiffExactSol`,
  `eqOn_convDiffExactSol_of_isConvDiffSol`.
- Equations `(2.2)`–`(2.3)`:
  `IsConvDiffLimitSol`, `convDiffPaperLimitFormula`,
  `not_isConvDiffLimitSol_paperFormula_const_one`, `isConvDiffLimitSol_paperFormula_iff`,
  `convDiffLimitSol`, `convDiffLimitSol_zero`, `convDiffLimitSol_one`,
  `isConvDiffLimitSol_convDiffLimitSol`, `eqOn_convDiffLimitSol_of_isConvDiffLimitSol`.
- Equations `(2.4)`–`(2.5)`:
  `convDiffCorrector`, `contDiff_convDiffCorrector`, `convDiffOp_convDiffCorrector_eq_zero`,
  `convDiffCorrector_zero`, `abs_convDiffCorrector_one_le`, `l2NormUnit_convDiffCorrector_le`.
- Equation `(2.6)`:
  `exists_convDiff_uniform_convergence`, `exists_convDiff_l2_convergence`,
  `exists_convDiffExactSol_l2_convergence`, `exists_convDiffConstOneSol_l2_convergence`,
  `exists_convDiffCosSol_l2_convergence`.
- Equations `(2.7)`–`(2.10)`:
  `enrichedConvDiffPINN`, `contDiff_enrichedConvDiffPINN`, `enrichedConvDiffPINN_zero`,
  `enrichedConvDiffPINN_one`, `deriv_enrichedConvDiffPINN`,
  `iteratedDeriv_two_enrichedConvDiffPINN`, `convDiffOp_enrichedConvDiffPINN_sub`,
  `enrichedConvDiffLoss`, `enrichedConvDiffLoss_nonneg`, `enrichedConvDiffLoss_eq_zero_iff`,
  `dirichletBoundaryLoss_enrichedConvDiffPINN_eq_zero`,
  `exists_uniform_bound_convDiff_enriched_residual`, `exists_uniform_bound_enrichedConvDiffLoss`.

## Formalization notes

In Subsection 2.1, Equation `(2.3)` writes the solution of `-u^0_x = f(x)`
on `(0, 1)`, `u^0(1) = 0` as the constant integral
$u^0(x) = \int_0^1 f\,dx$ rather than $u^0(x) = \int_x^1 f(s)\,ds$. For $f \equiv 1$, the printed
formula equals $1$, giving $-u^0_x(1/2) = 0 \ne 1$ and $u^0(1) = 1 \ne 0$
(`not_isConvDiffLimitSol_paperFormula_const_one`); in general it solves `(2.2)` iff $f \equiv 0$ on
$[0, 1]$ (`isConvDiffLimitSol_paperFormula_iff`). The unique $C^1([0, 1])$ solution is
$u^0(x) = \int_x^1 f(s)\,ds$ (`isConvDiffLimitSol_convDiffLimitSol`,
`eqOn_convDiffLimitSol_of_isConvDiffLimitSol`), whose outflow trace $u^0(0) = \int_0^1 f(s)\,ds$
(`convDiffLimitSol_zero`) matches the constant in `(2.3)` and `(2.5)`. See
`Papers/arxiv_2208_09145/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_09145

open scoped BigOperators ENNReal ContDiff

/-! ### 1. Singularly Perturbed Linear Convection-Diffusion BVP and Uniqueness -/

/-- Singularly perturbed 1D linear convection-diffusion differential operator
$L_\varepsilon u(x) = -\varepsilon u_{xx}(x) - u_x(x)$. -/
noncomputable def convDiffOp (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -ε * iteratedDeriv 2 u x - deriv u x

/-- Definitional unfolding of `convDiffOp`. -/
lemma convDiffOp_def (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε u x = -ε * iteratedDeriv 2 u x - deriv u x := rfl

/-- Pointwise evaluation of `convDiffOp`. -/
@[simp, grind =]
lemma convDiffOp_apply (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε u x = -ε * iteratedDeriv 2 u x - deriv u x := rfl

/-- Agreement between `convDiffOp ε` and `linearBVPOp ε 1 0`. -/
theorem convDiffOp_eq_linearBVPOp (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε u x = linearBVPOp ε 1 0 u x := by
  rw [convDiffOp_apply, linearBVPOp_apply]; ring

/-- Classical $C^2([0, 1])$ solution predicate for the singularly perturbed convection-diffusion
Dirichlet problem $-\varepsilon u_{xx} - u_x = f(x)$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
def IsConvDiffSol (ε : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, convDiffOp ε u x = f x) ∧
    u 0 = 0 ∧ u 1 = 0

/-- Definitional unfolding of `IsConvDiffSol`. -/
lemma isConvDiffSol_def (ε : ℝ) (f u : ℝ → ℝ) :
    IsConvDiffSol ε f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, convDiffOp ε u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Logical characterization of `IsConvDiffSol`. -/
@[simp, grind =]
lemma isConvDiffSol_iff (ε : ℝ) (f u : ℝ → ℝ) :
    IsConvDiffSol ε f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, convDiffOp ε u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Equivalence between `IsConvDiffSol ε f u` and `IsLinearBVPSol ε 1 0 f u`. -/
theorem isConvDiffSol_iff_isLinearBVPSol (ε : ℝ) (f u : ℝ → ℝ) :
    IsConvDiffSol ε f u ↔ IsLinearBVPSol ε 1 0 f u := by
  simp only [isConvDiffSol_iff, isLinearBVPSol_iff, convDiffOp_eq_linearBVPOp]

private lemma exists_continuous_ext_Icc' {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, g x = f x := by
  let proj : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hcont : Continuous proj := continuous_const.max (continuous_const.min continuous_id)
  have hmem : ∀ x, proj x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  refine ⟨fun x ↦ f (proj x), hf.comp_continuous hcont hmem, fun x hx ↦ congrArg f ?_⟩
  dsimp [proj]; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma one_sub_exp_neg_inv_pos {ε : ℝ} (hε : 0 < ε) : 0 < 1 - Real.exp (-1 / ε) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hε))

private lemma one_sub_exp_neg_inv_ne_zero {ε : ℝ} (hε : 0 < ε) : 1 - Real.exp (-1 / ε) ≠ 0 :=
  (one_sub_exp_neg_inv_pos hε).ne'

private lemma hasDerivAt_exp_div (ε x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (y / ε)) ((1 / ε) * Real.exp (x / ε)) x := by
  convert ((hasDerivAt_id' x).div_const ε).exp using 1; ring

private lemma hasDerivAt_exp_neg_div (ε x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y / ε)) (-(1 / ε) * Real.exp (-x / ε)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -y / ε) (-(1 / ε)) x := by
    convert ((hasDerivAt_id' x).neg).div_const ε using 1; ring
  convert hlin.exp using 1; ring

private lemma differentiableAt_of_Ioo {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ u x :=
  ((hu.contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le (by norm_num)).differentiableAt one_ne_zero

private lemma differentiableAt_deriv_of_Ioo {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (deriv u) x :=
  ((hu.contDiffAt (Icc_mem_nhds hx.1 hx.2)).derivWithin (m := 1) (by norm_num)).differentiableAt
    one_ne_zero

private lemma eq_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ z ∈ Set.Icc a b, HasDerivAt g 0 z) : g a = g b := by
  have hcont : ContinuousOn g (Set.Icc a b) := fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hab hcont
    fun z hz ↦ hd z (Set.Ioo_subset_Icc_self hz)
  linarith [(div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hab.ne')]

private lemma eq_zero_on_Icc_of_isConvDiffSol_zero {ε : ℝ} (hε : 0 < ε) {w : ℝ → ℝ}
    (hw : IsConvDiffSol ε (fun _ ↦ 0) w) : ∀ x ∈ Set.Icc (0 : ℝ) 1, w x = 0 := by
  rcases hw with ⟨hwC2, hode, hw0, hw1⟩
  let g : ℝ → ℝ := fun y ↦ Real.exp (y / ε) * deriv w y
  have hg_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g 0 y := fun y hy ↦ by
    have hdw : HasDerivAt (deriv w) (iteratedDeriv 2 w y) y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (differentiableAt_deriv_of_Ioo hwC2 hy).hasDerivAt
    convert (hasDerivAt_exp_div ε y).mul hdw using 1
    have h0 := hode y hy; rw [convDiffOp_apply] at h0
    have hne : ε ≠ 0 := hε.ne'
    have h2 : iteratedDeriv 2 w y = -(deriv w y) / ε := eq_div_of_mul_eq hne (by linarith)
    rw [h2]; field_simp [hne]; ring
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hg_const : ∀ y ∈ Set.Ioo (0 : ℝ) 1, g y = g (1 / 2) := fun y hy ↦ by
    rcases lt_trichotomy y (1 / 2) with hlt | rfl | hgt
    · exact eq_of_hasDerivAt_zero hlt fun z hz ↦
        hg_deriv z ⟨hy.1.trans_le hz.1, hz.2.trans_lt hhalf.2⟩
    · rfl
    · exact (eq_of_hasDerivAt_zero hgt fun z hz ↦
        hg_deriv z ⟨hhalf.1.trans_le hz.1, hz.2.trans_lt hy.2⟩).symm
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ :=
    exists_deriv_eq_zero zero_lt_one hwC2.continuousOn (hw0.trans hw1.symm)
  have hg_half : g (1 / 2) = 0 := by rw [← hg_const x₀ hx₀_mem]; simp [g, hx₀_zero]
  have hderiv_zero : ∀ y ∈ Set.Ioo (0 : ℝ) 1, deriv w y = 0 := fun y hy ↦
    (mul_eq_zero.mp ((hg_const y hy).trans hg_half)).resolve_left (Real.exp_pos _).ne'
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hx_pos
  · exact hw0
  · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope w hx_pos
      (hwC2.continuousOn.mono (Set.Icc_subset_Icc_right hx.2))
      (fun y hy ↦ (differentiableAt_of_Ioo hwC2 ⟨hy.1, hy.2.trans_le hx.2⟩).differentiableWithinAt)
    rw [hderiv_zero c ⟨hc_mem.1, hc_mem.2.trans_le hx.2⟩, sub_zero, hw0, sub_zero] at hc_eq
    exact (div_eq_zero_iff.mp hc_eq.symm).resolve_right hx_pos.ne'

/-- **Uniqueness of Classical Convection-Diffusion Solutions on $[0, 1]$**: for $\varepsilon > 0$
and any forcing $f : \mathbb{R} \to \mathbb{R}$, any two solutions $u_1, u_2$ satisfying
`IsConvDiffSol ε f` agree identically on $[0, 1]$. -/
theorem eqOn_of_isConvDiffSol {ε : ℝ} (hε : 0 < ε) {f u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsConvDiffSol ε f u₁) (hu₂ : IsConvDiffSol ε f u₂) :
    Set.EqOn u₁ u₂ (Set.Icc 0 1) := by
  let w : ℝ → ℝ := fun x ↦ u₁ x - u₂ x
  have hw : IsConvDiffSol ε (fun _ ↦ 0) w := by
    refine ⟨hu₁.1.sub hu₂.1, fun x hx ↦ ?_, by simp [w, hu₁.2.2.1, hu₂.2.2.1],
      by simp [w, hu₁.2.2.2, hu₂.2.2.2]⟩
    have hderiv_w : deriv w x = deriv u₁ x - deriv u₂ x :=
      ((differentiableAt_of_Ioo hu₁.1 hx).hasDerivAt.sub
        (differentiableAt_of_Ioo hu₂.1 hx).hasDerivAt).deriv
    have hderiv_eq : deriv w =ᶠ[nhds x] fun y ↦ deriv u₁ y - deriv u₂ y := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact ((differentiableAt_of_Ioo hu₁.1 hy).hasDerivAt.sub
        (differentiableAt_of_Ioo hu₂.1 hy).hasDerivAt).deriv
    have hdd1 : HasDerivAt (deriv u₁) (iteratedDeriv 2 u₁ x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (differentiableAt_deriv_of_Ioo hu₁.1 hx).hasDerivAt
    have hdd2 : HasDerivAt (deriv u₂) (iteratedDeriv 2 u₂ x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (differentiableAt_deriv_of_Ioo hu₂.1 hx).hasDerivAt
    have hiter_w : iteratedDeriv 2 w x = iteratedDeriv 2 u₁ x - iteratedDeriv 2 u₂ x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq.deriv_eq]
      exact (hdd1.sub hdd2).deriv
    have heq1 := hu₁.2.1 x hx; have heq2 := hu₂.2.1 x hx
    rw [convDiffOp_apply] at heq1 heq2 ⊢
    rw [hderiv_w, hiter_w]; linarith
  intro x hx
  exact sub_eq_zero.mp (eq_zero_on_Icc_of_isConvDiffSol_zero hε hw x hx)

/-- Closed-form classical solution
$u^\varepsilon(x) = \frac{1 - e^{-x/\varepsilon}}{1 - e^{-1/\varepsilon}} - x$ of the singularly
perturbed convection-diffusion benchmark with constant forcing $f \equiv 1$. -/
noncomputable def convDiffConstOneSol (ε : ℝ) (x : ℝ) : ℝ :=
  (1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)) - x

/-- Definitional unfolding of `convDiffConstOneSol`. -/
lemma convDiffConstOneSol_def (ε : ℝ) (x : ℝ) :
    convDiffConstOneSol ε x = (1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)) - x := rfl

/-- Pointwise evaluation of `convDiffConstOneSol`. -/
@[simp, grind =]
lemma convDiffConstOneSol_apply (ε : ℝ) (x : ℝ) :
    convDiffConstOneSol ε x = (1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)) - x := rfl

/-- Left Dirichlet boundary value `convDiffConstOneSol ε 0 = 0`. -/
@[grind =]
theorem convDiffConstOneSol_zero (ε : ℝ) : convDiffConstOneSol ε 0 = 0 := by simp

/-- Right Dirichlet boundary value `convDiffConstOneSol ε 1 = 0` for $\varepsilon > 0$. -/
@[grind =]
theorem convDiffConstOneSol_one {ε : ℝ} (hε : 0 < ε) : convDiffConstOneSol ε 1 = 0 := by
  rw [convDiffConstOneSol_def, div_self (one_sub_exp_neg_inv_ne_zero hε), sub_self]

private lemma hasDerivAt_convDiffConstOneSol (ε x : ℝ) :
    HasDerivAt (convDiffConstOneSol ε)
      (((1 / ε) * Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)) - 1) x := by
  rw [funext (convDiffConstOneSol_def ε)]
  have hnum : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y / ε)) ((1 / ε) * Real.exp (-x / ε)) x := by
    convert (hasDerivAt_exp_neg_div ε x).const_sub 1 using 1; ring
  exact (hnum.div_const (1 - Real.exp (-1 / ε))).sub (hasDerivAt_id' x)

private lemma hasDerivAt_deriv_convDiffConstOneSol (ε x : ℝ) :
    HasDerivAt (deriv (convDiffConstOneSol ε))
      ((-(1 / ε ^ 2) * Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε))) x := by
  rw [funext fun y ↦ (hasDerivAt_convDiffConstOneSol ε y).deriv]
  have hnum : HasDerivAt (fun y : ℝ ↦ (1 / ε) * Real.exp (-y / ε))
      (-(1 / ε ^ 2) * Real.exp (-x / ε)) x := by
    convert (hasDerivAt_exp_neg_div ε x).const_mul (1 / ε) using 1; ring
  simpa using (hnum.div_const (1 - Real.exp (-1 / ε))).sub_const 1

/-- For every $\varepsilon > 0$, `convDiffConstOneSol ε` solves the singularly perturbed
convection-diffusion Dirichlet problem with constant forcing $f \equiv 1$. -/
theorem isConvDiffSol_convDiffConstOneSol {ε : ℝ} (hε : 0 < ε) :
    IsConvDiffSol ε (fun _ ↦ 1) (convDiffConstOneSol ε) := by
  have hsmooth : ContDiff ℝ ⊤ (convDiffConstOneSol ε) := by
    rw [funext (convDiffConstOneSol_def ε)]; fun_prop
  refine ⟨(hsmooth.of_le le_top).contDiffOn, fun x _ ↦ ?_, convDiffConstOneSol_zero ε,
    convDiffConstOneSol_one hε⟩
  rw [convDiffOp_apply, (hasDerivAt_convDiffConstOneSol ε x).deriv,
    iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_convDiffConstOneSol ε x).deriv]
  have hne : ε ≠ 0 := hε.ne'
  have hd : 1 - Real.exp (-1 / ε) ≠ 0 := one_sub_exp_neg_inv_ne_zero hε
  field_simp [hne, hd]; ring

/-- Closed-form classical solution of the singularly perturbed convection-diffusion benchmark with
cosine forcing $f(x) = \cos x$. -/
noncomputable def convDiffCosSol (ε : ℝ) (x : ℝ) : ℝ :=
  (ε * Real.cos x - Real.sin x - ε) / (1 + ε ^ 2) +
    ((ε - (ε * Real.cos 1 - Real.sin 1)) / (1 + ε ^ 2)) *
      ((1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)))

/-- Definitional unfolding of `convDiffCosSol`. -/
lemma convDiffCosSol_def (ε : ℝ) (x : ℝ) :
    convDiffCosSol ε x =
      (ε * Real.cos x - Real.sin x - ε) / (1 + ε ^ 2) +
        ((ε - (ε * Real.cos 1 - Real.sin 1)) / (1 + ε ^ 2)) *
          ((1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε))) := rfl

/-- Pointwise evaluation of `convDiffCosSol`. -/
@[simp, grind =]
lemma convDiffCosSol_apply (ε : ℝ) (x : ℝ) :
    convDiffCosSol ε x =
      (ε * Real.cos x - Real.sin x - ε) / (1 + ε ^ 2) +
        ((ε - (ε * Real.cos 1 - Real.sin 1)) / (1 + ε ^ 2)) *
          ((1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε))) := rfl

private lemma hasDerivAt_convDiffCosSol (ε x : ℝ) :
    HasDerivAt (convDiffCosSol ε)
      ((-ε * Real.sin x - Real.cos x) / (1 + ε ^ 2) +
        ((ε - (ε * Real.cos 1 - Real.sin 1)) / (1 + ε ^ 2)) *
          (((1 / ε) * Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)))) x := by
  rw [funext (convDiffCosSol_def ε)]
  have htrig : HasDerivAt (fun y : ℝ ↦ ε * Real.cos y - Real.sin y - ε)
      (-ε * Real.sin x - Real.cos x) x := by
    convert (((Real.hasDerivAt_cos x).const_mul ε).sub (Real.hasDerivAt_sin x)).sub_const ε
      using 1; ring
  have hnum : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-y / ε)) ((1 / ε) * Real.exp (-x / ε)) x := by
    convert (hasDerivAt_exp_neg_div ε x).const_sub 1 using 1; ring
  exact (htrig.div_const (1 + ε ^ 2)).add
    ((hnum.div_const (1 - Real.exp (-1 / ε))).const_mul
      ((ε - (ε * Real.cos 1 - Real.sin 1)) / (1 + ε ^ 2)))

private lemma hasDerivAt_deriv_convDiffCosSol (ε x : ℝ) :
    HasDerivAt (deriv (convDiffCosSol ε))
      ((-ε * Real.cos x + Real.sin x) / (1 + ε ^ 2) +
        ((ε - (ε * Real.cos 1 - Real.sin 1)) / (1 + ε ^ 2)) *
          ((-(1 / ε ^ 2) * Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)))) x := by
  rw [funext fun y ↦ (hasDerivAt_convDiffCosSol ε y).deriv]
  have htrig : HasDerivAt (fun y : ℝ ↦ -ε * Real.sin y - Real.cos y)
      (-ε * Real.cos x + Real.sin x) x := by
    convert ((Real.hasDerivAt_sin x).const_mul (-ε)).sub (Real.hasDerivAt_cos x) using 1; ring
  have hnum : HasDerivAt (fun y : ℝ ↦ (1 / ε) * Real.exp (-y / ε))
      (-(1 / ε ^ 2) * Real.exp (-x / ε)) x := by
    convert (hasDerivAt_exp_neg_div ε x).const_mul (1 / ε) using 1; ring
  exact (htrig.div_const (1 + ε ^ 2)).add
    ((hnum.div_const (1 - Real.exp (-1 / ε))).const_mul
      ((ε - (ε * Real.cos 1 - Real.sin 1)) / (1 + ε ^ 2)))

/-- For every $\varepsilon > 0$, `convDiffCosSol ε` solves the singularly perturbed
convection-diffusion Dirichlet problem with forcing $f(x) = \cos x$. -/
theorem isConvDiffSol_convDiffCosSol {ε : ℝ} (hε : 0 < ε) :
    IsConvDiffSol ε Real.cos (convDiffCosSol ε) := by
  have hsmooth : ContDiff ℝ ⊤ (convDiffCosSol ε) := by
    rw [funext (convDiffCosSol_def ε)]; fun_prop
  have hd : 1 - Real.exp (-1 / ε) ≠ 0 := one_sub_exp_neg_inv_ne_zero hε
  have h1e : 1 + ε ^ 2 ≠ 0 := by positivity
  refine ⟨(hsmooth.of_le le_top).contDiffOn, fun x _ ↦ ?_, by rw [convDiffCosSol_def]; simp, ?_⟩
  · rw [convDiffOp_apply, (hasDerivAt_convDiffCosSol ε x).deriv,
      iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_convDiffCosSol ε x).deriv]
    have hne : ε ≠ 0 := hε.ne'
    field_simp [hne, hd, h1e]; ring
  · rw [convDiffCosSol_def, div_self hd, mul_one]; field_simp [h1e]; ring

/-! ### 2. Inflow Vanishing-Diffusivity Limit and Printed Formula Refutation -/

/-- Classical $C^1([0, 1])$ solution predicate for the vanishing-diffusivity inflow limit problem
$-u^0_x(x) = f(x)$ on $(0, 1)$ with inflow boundary value $u^0(1) = 0$. -/
def IsConvDiffLimitSol (f u₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u₀ (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv u₀ x = f x) ∧
    u₀ 1 = 0

/-- Definitional unfolding of `IsConvDiffLimitSol`. -/
lemma isConvDiffLimitSol_def (f u₀ : ℝ → ℝ) :
    IsConvDiffLimitSol f u₀ ↔
      ContDiffOn ℝ 1 u₀ (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv u₀ x = f x) ∧
        u₀ 1 = 0 := Iff.rfl

/-- Logical characterization of `IsConvDiffLimitSol`. -/
@[simp, grind =]
lemma isConvDiffLimitSol_iff (f u₀ : ℝ → ℝ) :
    IsConvDiffLimitSol f u₀ ↔
      ContDiffOn ℝ 1 u₀ (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv u₀ x = f x) ∧
        u₀ 1 = 0 := Iff.rfl

/-- Constant definite-integral formula $\int_0^1 f(s)\,ds$ printed in the source paper for the
formal vanishing-diffusivity limit. -/
noncomputable def convDiffPaperLimitFormula (f : ℝ → ℝ) (_x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, f s

/-- Definitional unfolding of `convDiffPaperLimitFormula`. -/
lemma convDiffPaperLimitFormula_def (f : ℝ → ℝ) (x : ℝ) :
    convDiffPaperLimitFormula f x = ∫ s in (0 : ℝ)..1, f s := rfl

/-- Pointwise evaluation of `convDiffPaperLimitFormula`. -/
@[simp, grind =]
lemma convDiffPaperLimitFormula_apply (f : ℝ → ℝ) (x : ℝ) :
    convDiffPaperLimitFormula f x = ∫ s in (0 : ℝ)..1, f s := rfl

/-- Because `convDiffPaperLimitFormula f` is independent of $x$, its derivative vanishes
identically, so $-u^0_x(1/2) = 0 \ne 1$ for constant forcing $f \equiv 1$. -/
theorem neg_deriv_paperFormula_const_one_ne :
    -deriv (convDiffPaperLimitFormula (fun _ ↦ (1 : ℝ))) (1 / 2) ≠ 1 := by
  have hconst : convDiffPaperLimitFormula (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by ext; simp
  rw [hconst, deriv_const]; norm_num

/-- For constant forcing $f \equiv 1$, `convDiffPaperLimitFormula (fun _ ↦ 1) 1` equals $1$,
violating the homogeneous inflow boundary condition $u^0(1) = 0$. -/
theorem convDiffPaperLimitFormula_const_one_at_one_ne_zero :
    convDiffPaperLimitFormula (fun _ ↦ (1 : ℝ)) 1 ≠ 0 := by simp

/-- **Counterexample for the Printed Limit Formula**: for the constant forcing benchmark
$f \equiv 1$, the constant integral `convDiffPaperLimitFormula (fun _ ↦ 1)` fails to solve the
inflow limit problem `IsConvDiffLimitSol`. -/
theorem not_isConvDiffLimitSol_paperFormula_const_one :
    ¬ IsConvDiffLimitSol (fun _ ↦ (1 : ℝ)) (convDiffPaperLimitFormula (fun _ ↦ (1 : ℝ))) :=
  fun h ↦ convDiffPaperLimitFormula_const_one_at_one_ne_zero h.2.2

/-- For $f$ continuous on $[0, 1]$, the constant formula `convDiffPaperLimitFormula f` satisfies
`IsConvDiffLimitSol` if and only if $f$ vanishes identically on $[0, 1]$. -/
theorem isConvDiffLimitSol_paperFormula_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsConvDiffLimitSol f (convDiffPaperLimitFormula f) ↔ ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = 0 := by
  constructor
  · rintro ⟨_, hode, _⟩ x hx
    obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_ext_Icc' hf
    have hconst := funext (convDiffPaperLimitFormula_def f)
    have hg_Ioo : Set.EqOn g (fun _ ↦ 0) (Set.Ioo 0 1) := fun y hy ↦ by
      have hy0 := hode y hy
      rw [hconst, deriv_const, neg_zero] at hy0
      exact (hg_eq y (Set.Ioo_subset_Icc_self hy)).trans hy0.symm
    have hcl : Set.Icc (0 : ℝ) 1 = closure (Set.Ioo (0 : ℝ) 1) := (closure_Ioo zero_ne_one).symm
    have hgx : g x = 0 := (hcl ▸ hg_Ioo.closure hg_cont continuous_const) hx
    exact (hg_eq x hx).symm.trans hgx
  · intro hf0
    have hint : ∫ s in (0 : ℝ)..1, f s = 0 := by
      have hc : ∫ s in (0 : ℝ)..1, f s = ∫ _s in (0 : ℝ)..1, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hs; exact hf0 s hs
      rw [hc]; simp
    have hfun : convDiffPaperLimitFormula f = fun _ ↦ (0 : ℝ) := by
      ext x; rw [convDiffPaperLimitFormula_def, hint]
    rw [hfun]
    exact ⟨contDiffOn_const, fun x hx ↦ by
      rw [deriv_const, neg_zero, hf0 x (Set.Ioo_subset_Icc_self hx)], rfl⟩

/-- Exact vanishing-diffusivity inflow limit solution $u^0(x) = \int_x^1 f(s)\,ds$. -/
noncomputable def convDiffLimitSol (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in x..1, f s

/-- Definitional unfolding of `convDiffLimitSol`. -/
lemma convDiffLimitSol_def (f : ℝ → ℝ) (x : ℝ) :
    convDiffLimitSol f x = ∫ s in x..1, f s := rfl

/-- Pointwise evaluation of `convDiffLimitSol`. -/
@[simp, grind =]
lemma convDiffLimitSol_apply (f : ℝ → ℝ) (x : ℝ) :
    convDiffLimitSol f x = ∫ s in x..1, f s := rfl

/-- Outflow boundary trace identity $u^0(0) = \int_0^1 f(s)\,ds$, matching the constant printed in
the source paper and used in the boundary-layer corrector. -/
@[grind =]
theorem convDiffLimitSol_zero (f : ℝ → ℝ) :
    convDiffLimitSol f 0 = ∫ s in (0 : ℝ)..1, f s := rfl

/-- Homogeneous inflow boundary value $u^0(1) = 0$ of `convDiffLimitSol f`. -/
@[grind =]
theorem convDiffLimitSol_one (f : ℝ → ℝ) : convDiffLimitSol f 1 = 0 := by simp

/-- **Existence of the Repaired Vanishing-Diffusivity Limit Solution**: for every $f$ continuous on
$[0, 1]$, `convDiffLimitSol f` ($u^0(x) = \int_x^1 f(s)\,ds$) is a classical $C^1([0, 1])$ solution
of $-u^0_x = f$ on $(0, 1)$ with $u^0(1) = 0$. -/
theorem isConvDiffLimitSol_convDiffLimitSol {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsConvDiffLimitSol f (convDiffLimitSol f) := by
  obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_ext_Icc' hf
  let U : ℝ → ℝ := fun x ↦ ∫ s in x..1, g s
  have hU_deriv : ∀ x, HasDerivAt U (-g x) x := fun x ↦ by
    have hsym : U = fun y ↦ -∫ s in (1 : ℝ)..y, g s :=
      funext fun y ↦ intervalIntegral.integral_symm 1 y
    rw [hsym]; exact (hg_cont.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
  have hU_C1 : ContDiff ℝ 1 U :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hU_deriv x).differentiableAt,
      (funext fun x ↦ (hU_deriv x).deriv) ▸ hg_cont.neg⟩
  have heq_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffLimitSol f x = U x := fun x hx ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hx.2] at hs; exact (hg_eq s ⟨hx.1.trans hs.1, hs.2⟩).symm
  refine ⟨hU_C1.contDiffOn.congr heq_Icc, fun x hx ↦ ?_, convDiffLimitSol_one f⟩
  have hev : convDiffLimitSol f =ᶠ[nhds x] U := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact heq_Icc y (Set.Ioo_subset_Icc_self hy)
  rw [hev.deriv_eq, (hU_deriv x).deriv, neg_neg, hg_eq x (Set.Ioo_subset_Icc_self hx)]

/-- **Uniqueness of the Vanishing-Diffusivity Limit Solution on $[0, 1]$**: for $f$ continuous on
$[0, 1]$, every $u_0$ satisfying `IsConvDiffLimitSol f u₀` agrees with `convDiffLimitSol f` on
$[0, 1]$. -/
theorem eqOn_convDiffLimitSol_of_isConvDiffLimitSol {f u₀ : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hu₀ : IsConvDiffLimitSol f u₀) :
    Set.EqOn u₀ (convDiffLimitSol f) (Set.Icc 0 1) := by
  rcases hu₀ with ⟨huC1, hode, hu1⟩
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hx_lt
  · simp [hu1]
  · have hderiv_sub : ∀ y ∈ Set.Ioo x 1, HasDerivAt u₀ (-f y) y := fun y hy ↦ by
      have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hy.1, hy.2⟩
      have hdiff : DifferentiableAt ℝ u₀ y :=
        (huC1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hy01.1 hy01.2)
      exact (show deriv u₀ y = -f y by linarith [hode y hy01]) ▸ hdiff.hasDerivAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
      (huC1.continuousOn.mono (Set.Icc_subset_Icc_left hx.1)) hderiv_sub
      ((hf.mono (Set.Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc hx.2).neg
    rw [intervalIntegral.integral_neg, hu1] at hftc
    rw [convDiffLimitSol_def]; linarith

/-- Explicit inflow limit profile $u^0(x) = 1 - x$ for constant forcing $f \equiv 1$. -/
theorem convDiffLimitSol_const_one (x : ℝ) :
    convDiffLimitSol (fun _ ↦ (1 : ℝ)) x = 1 - x := by simp

/-- Explicit inflow limit profile $u^0(x) = \sin 1 - \sin x$ for cosine forcing $f(x) = \cos x$. -/
theorem convDiffLimitSol_cos (x : ℝ) :
    convDiffLimitSol Real.cos x = Real.sin 1 - Real.sin x :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ Real.hasDerivAt_sin y)
    (Real.continuous_cos.intervalIntegrable x 1)

/-! ### 3. Outflow Boundary-Layer Corrector -/

/-- Outflow boundary-layer corrector $\varphi(x) = -u^0(0) e^{-x/\varepsilon}$ near $x = 0$. -/
noncomputable def convDiffCorrector (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -convDiffLimitSol f 0 * Real.exp (-x / ε)

/-- Definitional unfolding of `convDiffCorrector`. -/
lemma convDiffCorrector_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convDiffCorrector ε f x = -convDiffLimitSol f 0 * Real.exp (-x / ε) := rfl

/-- Pointwise evaluation of `convDiffCorrector`. -/
@[simp, grind =]
lemma convDiffCorrector_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convDiffCorrector ε f x = -convDiffLimitSol f 0 * Real.exp (-x / ε) := rfl

/-- For any $\varepsilon \in \mathbb{R}$ and $f : \mathbb{R} \to \mathbb{R}$, the corrector
`convDiffCorrector ε f` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_convDiffCorrector (ε : ℝ) (f : ℝ → ℝ) :
    ContDiff ℝ ⊤ (convDiffCorrector ε f) := by
  rw [funext (convDiffCorrector_def ε f)]; fun_prop

private lemma hasDerivAt_convDiffCorrector (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (convDiffCorrector ε f)
      ((convDiffLimitSol f 0 / ε) * Real.exp (-x / ε)) x := by
  rw [funext (convDiffCorrector_def ε f)]
  convert (hasDerivAt_exp_neg_div ε x).const_mul (-convDiffLimitSol f 0) using 1; ring

private lemma hasDerivAt_deriv_convDiffCorrector (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (deriv (convDiffCorrector ε f))
      (-(convDiffLimitSol f 0 / ε ^ 2) * Real.exp (-x / ε)) x := by
  rw [funext fun y ↦ (hasDerivAt_convDiffCorrector ε f y).deriv]
  convert (hasDerivAt_exp_neg_div ε x).const_mul (convDiffLimitSol f 0 / ε) using 1; ring

/-- For $\varepsilon > 0$, `convDiffCorrector ε f` satisfies the homogeneous convection-diffusion
equation $-\varepsilon \varphi_{xx}(x) - \varphi_x(x) = 0$ for all $x \in \mathbb{R}$. -/
theorem convDiffOp_convDiffCorrector_eq_zero {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε (convDiffCorrector ε f) x = 0 := by
  rw [convDiffOp_apply, (hasDerivAt_convDiffCorrector ε f x).deriv,
    iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_convDiffCorrector ε f x).deriv]
  have hne : ε ≠ 0 := hε.ne'; field_simp [hne]; ring

/-- Exact outflow boundary condition $\varphi(0) = -u^0(0)$ cancelling the discrepancy of $u^0$ at
$x = 0$. -/
@[grind =]
theorem convDiffCorrector_zero (ε : ℝ) (f : ℝ → ℝ) :
    convDiffCorrector ε f 0 = -convDiffLimitSol f 0 := by simp

/-- Exponentially small inflow trace bound $|\varphi(1)| \le |u^0(0)| e^{-1/\varepsilon}$ at
$x = 1$. -/
theorem abs_convDiffCorrector_one_le (ε : ℝ) (f : ℝ → ℝ) :
    |convDiffCorrector ε f 1| ≤ |convDiffLimitSol f 0| * Real.exp (-1 / ε) := by
  rw [convDiffCorrector_def, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]

/-- Sharp $L^2(0, 1)$ norm bound $\|\varphi\|_{L^2(0,1)} \le |u^0(0)| \sqrt{\varepsilon / 2}$ for
$\varepsilon > 0$. -/
theorem l2NormUnit_convDiffCorrector_le {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) :
    l2NormUnit (convDiffCorrector ε f) ≤ |convDiffLimitSol f 0| * Real.sqrt (ε / 2) := by
  rw [funext (convDiffCorrector_def ε f), l2NormUnit_const_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (l2NormUnit_exp_neg_div_le hε) (abs_nonneg _)

/-! ### 4. Exact Duhamel Solution and Singular Perturbation $L^2(0, 1)$ Convergence -/

/-- Exponentially weighted Duhamel convolution integral
$R_\varepsilon(x) = \int_0^x e^{-(x - t)/\varepsilon} f(t)\,dt$. -/
noncomputable def convDiffLayerIntegral (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, Real.exp (-(x - t) / ε) * f t

/-- Definitional unfolding of `convDiffLayerIntegral`. -/
lemma convDiffLayerIntegral_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convDiffLayerIntegral ε f x = ∫ t in (0 : ℝ)..x, Real.exp (-(x - t) / ε) * f t := rfl

/-- Pointwise evaluation of `convDiffLayerIntegral`. -/
@[simp, grind =]
lemma convDiffLayerIntegral_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convDiffLayerIntegral ε f x = ∫ t in (0 : ℝ)..x, Real.exp (-(x - t) / ε) * f t := rfl

/-- Exact closed-form Green/Duhamel representation of the classical solution $u^\varepsilon$ to
$-\varepsilon u^\varepsilon_{xx} - u^\varepsilon_x = f$ on $(0, 1)$ with
$u^\varepsilon(0) = u^\varepsilon(1) = 0$. -/
noncomputable def convDiffExactSol (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  convDiffLimitSol f x + convDiffCorrector ε f x + convDiffLayerIntegral ε f x +
    ((convDiffLimitSol f 0 * Real.exp (-1 / ε) - convDiffLayerIntegral ε f 1) /
      (1 - Real.exp (-1 / ε))) * (1 - Real.exp (-x / ε))

/-- Definitional unfolding of `convDiffExactSol`. -/
lemma convDiffExactSol_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convDiffExactSol ε f x =
      convDiffLimitSol f x + convDiffCorrector ε f x + convDiffLayerIntegral ε f x +
        ((convDiffLimitSol f 0 * Real.exp (-1 / ε) - convDiffLayerIntegral ε f 1) /
          (1 - Real.exp (-1 / ε))) * (1 - Real.exp (-x / ε)) := rfl

/-- Pointwise evaluation of `convDiffExactSol`. -/
@[simp, grind =]
lemma convDiffExactSol_apply (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convDiffExactSol ε f x =
      convDiffLimitSol f x + convDiffCorrector ε f x + convDiffLayerIntegral ε f x +
        ((convDiffLimitSol f 0 * Real.exp (-1 / ε) - convDiffLayerIntegral ε f 1) /
          (1 - Real.exp (-1 / ε))) * (1 - Real.exp (-x / ε)) := rfl

/-- Left Dirichlet boundary value `convDiffExactSol ε f 0 = 0`. -/
@[grind =]
theorem convDiffExactSol_zero (ε : ℝ) (f : ℝ → ℝ) : convDiffExactSol ε f 0 = 0 := by simp

/-- Right Dirichlet boundary value `convDiffExactSol ε f 1 = 0` for $\varepsilon > 0$. -/
@[grind =]
theorem convDiffExactSol_one {ε : ℝ} (hε : 0 < ε) (f : ℝ → ℝ) :
    convDiffExactSol ε f 1 = 0 := by
  rw [convDiffExactSol_def, convDiffLimitSol_one, convDiffCorrector_def,
    div_mul_cancel₀ _ (one_sub_exp_neg_inv_ne_zero hε)]; ring

private lemma convDiffLayerIntegral_eq_exp_mul (ε : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    convDiffLayerIntegral ε g x =
      Real.exp (-x / ε) * ∫ t in (0 : ℝ)..x, Real.exp (t / ε) * g t := by
  rw [convDiffLayerIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show -(x - t) / ε = -x / ε + t / ε by ring, Real.exp_add, mul_assoc]

/-- **Classical Existence for the Convection-Diffusion Dirichlet Problem**: for every
$\varepsilon > 0$ and every $f$ continuous on $[0, 1]$, `convDiffExactSol ε f` is a $C^2([0, 1])$
classical solution of $-\varepsilon u_{xx} - u_x = f$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
theorem isConvDiffSol_convDiffExactSol {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsConvDiffSol ε f (convDiffExactSol ε f) := by
  obtain ⟨g, hg_cont, hg_eq⟩ := exists_continuous_ext_Icc' hf
  have hne : ε ≠ 0 := hε.ne'
  let U₀ : ℝ → ℝ := convDiffLimitSol g
  let Ig : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, Real.exp (t / ε) * g t
  let Rg : ℝ → ℝ := convDiffLayerIntegral ε g
  let Sg : ℝ → ℝ := fun x ↦ U₀ x + Rg x
  let c : ℝ := (U₀ 0 * Real.exp (-1 / ε) - Rg 1) / (1 - Real.exp (-1 / ε))
  let Kg : ℝ → ℝ := fun x ↦ convDiffCorrector ε g x + c * (1 - Real.exp (-x / ε))
  let Vg : ℝ → ℝ := convDiffExactSol ε g
  have hU₀_deriv : ∀ x, HasDerivAt U₀ (-g x) x := fun x ↦ by
    have hsym : U₀ = fun y ↦ -∫ s in (1 : ℝ)..y, g s :=
      funext fun y ↦ intervalIntegral.integral_symm 1 y
    rw [hsym]; exact (hg_cont.integral_hasStrictDerivAt 1 x).hasDerivAt.neg
  have hIg_int : Continuous (fun t ↦ Real.exp (t / ε) * g t) :=
    (Real.continuous_exp.comp (continuous_id.div_const ε)).mul hg_cont
  have hIg_deriv : ∀ x, HasDerivAt Ig (Real.exp (x / ε) * g x) x := fun x ↦
    (hIg_int.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hIg_C1 : ContDiff ℝ 1 Ig :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hIg_deriv x).differentiableAt,
      (funext fun x ↦ (hIg_deriv x).deriv) ▸ hIg_int⟩
  have hRg_eq : Rg = fun x ↦ Real.exp (-x / ε) * Ig x :=
    funext (convDiffLayerIntegral_eq_exp_mul ε g)
  have hRg_C1 : ContDiff ℝ 1 Rg := by
    rw [hRg_eq]; exact (by fun_prop : ContDiff ℝ 1 fun x : ℝ ↦ Real.exp (-x / ε)).mul hIg_C1
  have hRg_deriv : ∀ x, HasDerivAt Rg (-Rg x / ε + g x) x := fun x ↦ by
    have hprod : HasDerivAt (fun y ↦ Real.exp (-y / ε) * Ig y)
        (-(1 / ε) * Real.exp (-x / ε) * Ig x +
          Real.exp (-x / ε) * (Real.exp (x / ε) * g x)) x :=
      (hasDerivAt_exp_neg_div ε x).mul (hIg_deriv x)
    rw [← hRg_eq] at hprod
    convert hprod using 1
    have hexp_cancel : Real.exp (-x / ε) * Real.exp (x / ε) = 1 := by
      rw [← Real.exp_add, show -x / ε + x / ε = 0 by ring, Real.exp_zero]
    calc -Rg x / ε + g x = -(1 / ε) * (Real.exp (-x / ε) * Ig x) +
          (Real.exp (-x / ε) * Real.exp (x / ε)) * g x := by
            rw [← congrFun hRg_eq x, hexp_cancel]; ring
      _ = -(1 / ε) * Real.exp (-x / ε) * Ig x +
          Real.exp (-x / ε) * (Real.exp (x / ε) * g x) := by ring
  have hSg_deriv : ∀ x, HasDerivAt Sg (-Rg x / ε) x := fun x ↦ by
    convert (hU₀_deriv x).add (hRg_deriv x) using 1; ring
  have hSg_C2 : ContDiff ℝ 2 Sg := by
    change ContDiff ℝ ((1 : ℕ∞ω) + 1) Sg
    refine contDiff_succ_iff_deriv.mpr ⟨fun x ↦ (hSg_deriv x).differentiableAt, by simp, ?_⟩
    rw [funext fun x ↦ (hSg_deriv x).deriv]
    exact hRg_C1.neg.div_const ε
  have hKg_smooth : ContDiff ℝ ⊤ Kg :=
    (contDiff_convDiffCorrector ε g).add (by fun_prop)
  have hVg_decomp : Vg = fun x ↦ Sg x + Kg x := by
    ext x; dsimp [Vg, Sg, Kg, U₀, Rg, c]; ring
  have hVg_C2 : ContDiff ℝ 2 Vg := hVg_decomp ▸ hSg_C2.add (hKg_smooth.of_le le_top)
  have hU₀_congr : ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffLimitSol f x = U₀ x := fun x hx ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hx.2] at hs; exact (hg_eq s ⟨hx.1.trans hs.1, hs.2⟩).symm
  have hRg_congr : ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffLayerIntegral ε f x = Rg x := fun x hx ↦
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hx.1] at ht; rw [hg_eq t ⟨ht.1, ht.2.trans hx.2⟩]
  have heq_Icc : ∀ x ∈ Set.Icc (0 : ℝ) 1, convDiffExactSol ε f x = Vg x := fun x hx ↦ by
    change convDiffExactSol ε f x = convDiffExactSol ε g x
    rw [convDiffExactSol_def, convDiffExactSol_def, convDiffCorrector_def, convDiffCorrector_def,
      hU₀_congr x hx, hU₀_congr 0 ⟨le_rfl, zero_le_one⟩, hRg_congr x hx,
      hRg_congr 1 ⟨zero_le_one, le_rfl⟩]
  refine ⟨hVg_C2.contDiffOn.congr heq_Icc, fun x hx ↦ ?_, convDiffExactSol_zero ε f,
    convDiffExactSol_one hε f⟩
  have hev : convDiffExactSol ε f =ᶠ[nhds x] Vg := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact heq_Icc y (Set.Ioo_subset_Icc_self hy)
  have hev_deriv : deriv (convDiffExactSol ε f) =ᶠ[nhds x] deriv Vg := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hy_ev : convDiffExactSol ε f =ᶠ[nhds y] Vg := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact heq_Icc z (Set.Ioo_subset_Icc_self hz)
    exact hy_ev.deriv_eq
  have hKg_deriv : ∀ y, HasDerivAt Kg (((U₀ 0 + c) / ε) * Real.exp (-y / ε)) y := fun y ↦ by
    have h1 := hasDerivAt_convDiffCorrector ε g y
    have h2 : HasDerivAt (fun z : ℝ ↦ c * (1 - Real.exp (-z / ε)))
        ((c / ε) * Real.exp (-y / ε)) y := by
      convert ((hasDerivAt_exp_neg_div ε y).const_sub 1).const_mul c using 1; ring
    convert h1.add h2 using 1
    change ((U₀ 0 + c) / ε) * Real.exp (-y / ε) =
      (U₀ 0 / ε) * Real.exp (-y / ε) + (c / ε) * Real.exp (-y / ε)
    ring
  have hVg_deriv : ∀ y, HasDerivAt Vg
      (-Rg y / ε + ((U₀ 0 + c) / ε) * Real.exp (-y / ε)) y := fun y ↦ by
    rw [hVg_decomp]; exact (hSg_deriv y).add (hKg_deriv y)
  have hVg_deriv2 : HasDerivAt (deriv Vg)
      (-(-Rg x / ε + g x) / ε - ((U₀ 0 + c) / ε ^ 2) * Real.exp (-x / ε)) x := by
    rw [funext fun y ↦ (hVg_deriv y).deriv]
    have hd1 := ((hRg_deriv x).neg).div_const ε
    have hd2 : HasDerivAt (fun y ↦ ((U₀ 0 + c) / ε) * Real.exp (-y / ε))
        (-((U₀ 0 + c) / ε ^ 2) * Real.exp (-x / ε)) x := by
      convert (hasDerivAt_exp_neg_div ε x).const_mul ((U₀ 0 + c) / ε) using 1; ring
    convert hd1.add hd2 using 1; ring
  rw [convDiffOp_apply, hev.deriv_eq, iteratedDeriv_succ, iteratedDeriv_one, hev_deriv.deriv_eq,
    (hVg_deriv x).deriv, hVg_deriv2.deriv, ← hg_eq x (Set.Ioo_subset_Icc_self hx)]
  field_simp [hne]; ring

/-- **Representation and Uniqueness Theorem**: for $\varepsilon > 0$ and $f$ continuous on $[0, 1]$,
every classical solution $u$ satisfying `IsConvDiffSol ε f u` coincides with
`convDiffExactSol ε f` throughout $[0, 1]$. -/
theorem eqOn_convDiffExactSol_of_isConvDiffSol {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hu : IsConvDiffSol ε f u) :
    Set.EqOn u (convDiffExactSol ε f) (Set.Icc 0 1) :=
  eqOn_of_isConvDiffSol hε hu (isConvDiffSol_convDiffExactSol hε hf)

/-- Agreement on $[0, 1]$ between `convDiffExactSol ε (fun _ ↦ 1)` and `convDiffConstOneSol ε`. -/
theorem eqOn_convDiffExactSol_const_one {ε : ℝ} (hε : 0 < ε) :
    Set.EqOn (convDiffExactSol ε (fun _ ↦ 1)) (convDiffConstOneSol ε) (Set.Icc 0 1) :=
  eqOn_of_isConvDiffSol hε (isConvDiffSol_convDiffExactSol hε continuousOn_const)
    (isConvDiffSol_convDiffConstOneSol hε)

/-- Agreement on $[0, 1]$ between `convDiffExactSol ε Real.cos` and `convDiffCosSol ε`. -/
theorem eqOn_convDiffExactSol_cos {ε : ℝ} (hε : 0 < ε) :
    Set.EqOn (convDiffExactSol ε Real.cos) (convDiffCosSol ε) (Set.Icc 0 1) :=
  eqOn_of_isConvDiffSol hε (isConvDiffSol_convDiffExactSol hε Real.continuous_cos.continuousOn)
    (isConvDiffSol_convDiffCosSol hε)

private lemma abs_convDiffLimitSol_zero_le {f : ℝ → ℝ} {M : ℝ}
    (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M) : |convDiffLimitSol f 0| ≤ M := by
  rw [convDiffLimitSol_def, ← Real.norm_eq_abs]
  have hdom : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖f t‖ ≤ M := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]; exact hb t (Set.Ioc_subset_Icc_self ht)
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hdom

private lemma abs_convDiffLayerIntegral_le_mul_eps {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |convDiffLayerIntegral ε f x| ≤ M * ε := by
  rw [convDiffLayerIntegral_def]
  have hg_cont : Continuous (fun t ↦ M * Real.exp (-(x - t) / ε)) := by fun_prop
  have hdom : ∀ t ∈ Set.Ioc (0 : ℝ) x,
      ‖Real.exp (-(x - t) / ε) * f t‖ ≤ M * Real.exp (-(x - t) / ε) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hb t ⟨ht.1.le, ht.2.trans hx.2⟩) (Real.exp_pos _).le
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hx.1
    (MeasureTheory.ae_of_all MeasureTheory.volume hdom) (hg_cont.intervalIntegrable 0 x)
  rw [Real.norm_eq_abs] at h1
  let G : ℝ → ℝ := fun t ↦ M * ε * Real.exp (-(x - t) / ε)
  have hG_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt G (M * Real.exp (-(x - t) / ε)) t :=
    fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -(x - s) / ε) (1 / ε) t := by
        convert (((hasDerivAt_id' t).const_sub x).neg).div_const ε using 1; ring
      convert (hlin.exp).const_mul (M * ε) using 1
      have hne : ε ≠ 0 := hε.ne'; field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg_cont.intervalIntegrable 0 x)]
    at h1
  dsimp [G] at h1
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero] at h1
  linarith [show 0 ≤ M * ε * Real.exp (-x / ε) by positivity]

private lemma abs_convDiffLayerIntegral_le_const {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |convDiffLayerIntegral ε f x| ≤ M := by
  rw [convDiffLayerIntegral_def, ← Real.norm_eq_abs]
  have hdom : ∀ t ∈ Set.uIoc (0 : ℝ) x, ‖Real.exp (-(x - t) / ε) * f t‖ ≤ M := fun t ht ↦ by
    rw [Set.uIoc_of_le hx.1] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-(x - t) / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) hε.le)
    exact (mul_le_mul hexp_le (hb t ⟨ht.1.le, ht.2.trans hx.2⟩) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul M)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hdom
  rw [sub_zero, abs_of_nonneg hx.1] at h1
  exact h1.trans (mul_le_of_le_one_right hM hx.2)

private lemma exp_ratio_nonneg_and_le_one {ε x : ℝ} (hε : 0 < ε) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)) ∧
      (1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)) ≤ 1 := by
  have hd_pos := one_sub_exp_neg_inv_pos hε
  have hexp_le : Real.exp (-x / ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) hε.le)
  have hexp_ge : Real.exp (-1 / ε) ≤ Real.exp (-x / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hx.2]) hε.le)
  exact ⟨div_nonneg (by linarith) hd_pos.le, (div_le_one hd_pos).mpr (by linarith)⟩

private lemma pointwise_convDiffExactSol_remainder_le {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |convDiffExactSol ε f x - (convDiffLimitSol f x + convDiffCorrector ε f x)| ≤ 3 * M * ε := by
  have hRx := abs_convDiffLayerIntegral_le_mul_eps hε hM hb hx
  have hR1 := abs_convDiffLayerIntegral_le_mul_eps hε hM hb ⟨zero_le_one, le_rfl⟩
  have hu0 : |convDiffLimitSol f 0 * Real.exp (-1 / ε)| ≤ M * ε := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (abs_convDiffLimitSol_zero_le hb) (exp_neg_inv_le hε) (Real.exp_pos _).le hM
  obtain ⟨hq0, hq1⟩ := exp_ratio_nonneg_and_le_one hε hx
  let q : ℝ := (1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε))
  have hb_term :
      |(convDiffLimitSol f 0 * Real.exp (-1 / ε) - convDiffLayerIntegral ε f 1) * q| ≤
        2 * M * ε := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq1).trans (by
      rw [abs_le]; constructor <;> linarith [abs_le.mp hu0, abs_le.mp hR1])
  have hrem : convDiffExactSol ε f x - (convDiffLimitSol f x + convDiffCorrector ε f x) =
      convDiffLayerIntegral ε f x +
        (convDiffLimitSol f 0 * Real.exp (-1 / ε) - convDiffLayerIntegral ε f 1) * q := by
    dsimp [q]; ring
  rw [hrem, abs_le]; constructor <;> linarith [abs_le.mp hRx, abs_le.mp hb_term]

private lemma pointwise_convDiffExactSol_sub_limit_le_const {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |convDiffExactSol ε f x - convDiffLimitSol f x| ≤ 4 * M := by
  have hRx := abs_convDiffLayerIntegral_le_const hε hM hb hx
  have hR1 := abs_convDiffLayerIntegral_le_const hε hM hb ⟨zero_le_one, le_rfl⟩
  have hu0_abs := abs_convDiffLimitSol_zero_le hb
  have hcorr : |convDiffCorrector ε f x| ≤ M := by
    rw [convDiffCorrector_def, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) hε.le))).trans hu0_abs
  have ht1 : |convDiffLimitSol f 0 * Real.exp (-1 / ε)| ≤ M := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le))).trans hu0_abs
  obtain ⟨hq0, hq1⟩ := exp_ratio_nonneg_and_le_one hε hx
  let q : ℝ := (1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε))
  have hb_le :
      |(convDiffLimitSol f 0 * Real.exp (-1 / ε) - convDiffLayerIntegral ε f 1) * q| ≤ 2 * M := by
    rw [abs_mul, abs_of_nonneg hq0]
    exact (mul_le_of_le_one_right (abs_nonneg _) hq1).trans (by
      rw [abs_le]; constructor <;> linarith [abs_le.mp ht1, abs_le.mp hR1])
  have hdiff : convDiffExactSol ε f x - convDiffLimitSol f x =
      convDiffCorrector ε f x + convDiffLayerIntegral ε f x +
        (convDiffLimitSol f 0 * Real.exp (-1 / ε) - convDiffLayerIntegral ε f 1) * q := by
    dsimp [q]; ring
  rw [hdiff, abs_le]
  constructor <;> linarith [abs_le.mp hcorr, abs_le.mp hRx, abs_le.mp hb_le]

/-- **Uniform $L^\infty[0, 1]$ First-Order Asymptotic Convergence**: for every $f$ continuous on
$[0, 1]$, there exists a constant $\kappa > 0$ independent of $\varepsilon$ such that for every
$\varepsilon > 0$, every classical solution $u^\varepsilon$ of `IsConvDiffSol ε f`, and every
$x \in [0, 1]$, $|u^\varepsilon(x) - (u^0(x) + \varphi(x))| \le \kappa \varepsilon$. -/
theorem exists_convDiff_uniform_convergence {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, IsConvDiffSol ε f u →
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |u x - (convDiffLimitSol f x + convDiffCorrector ε f x)| ≤ κ * ε := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M := fun t ht ↦ by
    rw [← Real.norm_eq_abs]; exact (hM₀ t ht).trans (le_max_right 1 M₀)
  refine ⟨3 * M, by positivity, fun {ε} hε {u} hu x hx ↦ ?_⟩
  rw [eqOn_convDiffExactSol_of_isConvDiffSol hε hf hu hx]
  exact pointwise_convDiffExactSol_remainder_le hε hM_pos.le hb hx

/-- **Singular Perturbation $L^2(0, 1)$ Convergence Theorem**: for every $f$ continuous on $[0, 1]$,
there exists a constant $\kappa > 0$ independent of $\varepsilon$ such that for every
$\varepsilon > 0$ and every classical solution $u^\varepsilon$ satisfying `IsConvDiffSol ε f`,
$$\|u^\varepsilon - (u^0 + \varphi)\|_{L^2(0,1)} \le \kappa \varepsilon \quad\text{and}\quad
\|u^\varepsilon - u^0\|_{L^2(0,1)} \le \kappa \varepsilon^{1/2}.$$ -/
theorem exists_convDiff_l2_convergence {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, IsConvDiffSol ε f u →
      l2NormUnit (fun x ↦ u x - (convDiffLimitSol f x + convDiffCorrector ε f x)) ≤ κ * ε ∧
        l2NormUnit (fun x ↦ u x - convDiffLimitSol f x) ≤ κ * ε ^ ((1 : ℝ) / 2) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M := fun t ht ↦ by
    rw [← Real.norm_eq_abs]; exact (hM₀ t ht).trans (le_max_right 1 M₀)
  refine ⟨4 * M, by positivity, fun {ε} hε {u} hu ↦ ?_⟩
  have heq := eqOn_convDiffExactSol_of_isConvDiffSol hε hf hu
  have hu_cont := hu.1.continuousOn
  have hu0_cont := (isConvDiffLimitSol_convDiffLimitSol hf).1.continuousOn
  have hφ_cont : ContinuousOn (convDiffCorrector ε f) (Set.Icc 0 1) :=
    (contDiff_convDiffCorrector ε f).continuous.continuousOn
  let rem : ℝ → ℝ := fun x ↦ u x - (convDiffLimitSol f x + convDiffCorrector ε f x)
  have hrem_cont : ContinuousOn rem (Set.Icc 0 1) := hu_cont.sub (hu0_cont.add hφ_cont)
  have hrem_l2 : l2NormUnit rem ≤ 3 * M * ε :=
    l2NormUnit_le_of_forall_abs_le hrem_cont (by positivity) fun x hx ↦ by
      dsimp [rem]; rw [heq hx]; exact pointwise_convDiffExactSol_remainder_le hε hM_pos.le hb hx
  refine ⟨by linarith [mul_pos hM_pos hε], ?_⟩
  rw [← Real.sqrt_eq_rpow]
  by_cases hε1 : ε ≤ 1
  · have hdecomp : (fun x ↦ u x - convDiffLimitSol f x) = rem + convDiffCorrector ε f := by
      ext x; dsimp [rem]; ring
    rw [hdecomp]
    have htri := l2NormUnit_add_le (memLp_unitInterval_of_continuousOn hrem_cont)
      (memLp_unitInterval_of_continuousOn hφ_cont)
    have hφ_l2 : l2NormUnit (convDiffCorrector ε f) ≤ M * Real.sqrt ε :=
      (l2NormUnit_convDiffCorrector_le hε f).trans
        (mul_le_mul (abs_convDiffLimitSol_zero_le hb) (Real.sqrt_le_sqrt (by linarith))
          (Real.sqrt_nonneg _) hM_pos.le)
    have heps_le_sqrt : ε ≤ Real.sqrt ε :=
      (Real.sqrt_sq hε.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left heps_le_sqrt (by positivity : 0 ≤ 3 * M)]
  · push Not at hε1
    have h1_le_sqrt : 1 ≤ Real.sqrt ε := Real.sqrt_one ▸ Real.sqrt_le_sqrt hε1.le
    have hconst_l2 : l2NormUnit (fun x ↦ u x - convDiffLimitSol f x) ≤ 4 * M :=
      l2NormUnit_le_of_forall_abs_le (hu_cont.sub hu0_cont) (by positivity) fun x hx ↦ by
        rw [heq hx]; exact pointwise_convDiffExactSol_sub_limit_le_const hε hM_pos.le hb hx
    nlinarith [mul_le_mul_of_nonneg_left h1_le_sqrt (by positivity : 0 ≤ 4 * M)]

/-- Direct specialization of the $L^2(0, 1)$ singular perturbation convergence bounds to
`convDiffExactSol ε f` for every $f$ continuous on $[0, 1]$ and every $\varepsilon > 0$. -/
theorem exists_convDiffExactSol_l2_convergence {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε →
      l2NormUnit (fun x ↦
        convDiffExactSol ε f x - (convDiffLimitSol f x + convDiffCorrector ε f x)) ≤ κ * ε ∧
      l2NormUnit (fun x ↦ convDiffExactSol ε f x - convDiffLimitSol f x) ≤
        κ * ε ^ ((1 : ℝ) / 2) := by
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_convDiff_l2_convergence hf
  exact ⟨κ, hκ_pos, fun {ε} hε ↦ hκ hε (isConvDiffSol_convDiffExactSol hε hf)⟩

/-- Concrete $L^2(0, 1)$ singular perturbation convergence for the constant-forcing benchmark
solution `convDiffConstOneSol ε` ($f \equiv 1$). -/
theorem exists_convDiffConstOneSol_l2_convergence :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε →
      l2NormUnit (fun x ↦ convDiffConstOneSol ε x -
        (convDiffLimitSol (fun _ ↦ 1) x + convDiffCorrector ε (fun _ ↦ 1) x)) ≤ κ * ε ∧
      l2NormUnit (fun x ↦ convDiffConstOneSol ε x - convDiffLimitSol (fun _ ↦ 1) x) ≤
        κ * ε ^ ((1 : ℝ) / 2) := by
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_convDiff_l2_convergence (f := fun _ ↦ 1) continuousOn_const
  exact ⟨κ, hκ_pos, fun {ε} hε ↦ hκ hε (isConvDiffSol_convDiffConstOneSol hε)⟩

/-- Concrete $L^2(0, 1)$ singular perturbation convergence for the cosine-forcing benchmark solution
`convDiffCosSol ε` ($f(x) = \cos x$). -/
theorem exists_convDiffCosSol_l2_convergence :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε →
      l2NormUnit (fun x ↦ convDiffCosSol ε x -
        (convDiffLimitSol Real.cos x + convDiffCorrector ε Real.cos x)) ≤ κ * ε ∧
      l2NormUnit (fun x ↦ convDiffCosSol ε x - convDiffLimitSol Real.cos x) ≤
        κ * ε ^ ((1 : ℝ) / 2) := by
  obtain ⟨κ, hκ_pos, hκ⟩ := exists_convDiff_l2_convergence Real.continuous_cos.continuousOn
  exact ⟨κ, hκ_pos, fun {ε} hε ↦ hκ hε (isConvDiffSol_convDiffCosSol hε)⟩

/-! ### 5. Semi-Analytic Enriched Two-Layer PINN and $\varepsilon$-Uniform Residual Boundedness -/

/-- Corrector-enriched semi-analytic two-layer PINN ansatz
$\widetilde{u}(x;\theta) = (x - 1)(\hat{u}(x;\theta) - \hat{u}(0;\theta) e^{-x/\varepsilon})$ for
the singularly perturbed convection-diffusion problem. -/
noncomputable def enrichedConvDiffPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) : ℝ :=
  (x - 1) * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε))

/-- Definitional unfolding of `enrichedConvDiffPINN`. -/
lemma enrichedConvDiffPINN_def {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    enrichedConvDiffPINN ε θ x =
      (x - 1) * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) := rfl

/-- Pointwise evaluation of `enrichedConvDiffPINN`. -/
@[simp, grind =]
lemma enrichedConvDiffPINN_apply {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    enrichedConvDiffPINN ε θ x =
      (x - 1) * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) := rfl

/-- Every enriched two-layer PINN `enrichedConvDiffPINN ε θ` is smooth ($C^\infty$) on
$\mathbb{R}$. -/
theorem contDiff_enrichedConvDiffPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    ContDiff ℝ ⊤ (enrichedConvDiffPINN ε θ) := by
  have hlin : ContDiff ℝ ⊤ (fun x : ℝ ↦ x - 1) := contDiff_id.sub contDiff_const
  have hexp : ContDiff ℝ ⊤ (fun x : ℝ ↦ twoLayerRaw θ 0 * Real.exp (-x / ε)) := by fun_prop
  rw [funext (enrichedConvDiffPINN_def ε θ)]
  exact hlin.mul ((contDiff_twoLayerRaw θ).sub hexp)

/-- Exact outflow Dirichlet boundary condition $\widetilde{u}(0;\theta) = 0$ enforced by
subtracting $\hat{u}(0;\theta)e^{-x/\varepsilon}$. -/
@[grind =]
theorem enrichedConvDiffPINN_zero {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    enrichedConvDiffPINN ε θ 0 = 0 := by simp

/-- Exact inflow Dirichlet boundary condition $\widetilde{u}(1;\theta) = 0$ enforced by the factor
$(x - 1)$. -/
@[grind =]
theorem enrichedConvDiffPINN_one {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    enrichedConvDiffPINN ε θ 1 = 0 := by simp

private lemma hasDerivAt_enrichedConvDiffPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    HasDerivAt (enrichedConvDiffPINN ε θ)
      ((twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) +
        (x - 1) * (deriv (twoLayerRaw θ) x +
          (1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε))) x := by
  rw [funext (enrichedConvDiffPINN_def ε θ)]
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  have hu : HasDerivAt (fun y : ℝ ↦ twoLayerRaw θ y) (deriv (twoLayerRaw θ) x) x :=
    (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x).hasDerivAt
  have hexp : HasDerivAt (fun y : ℝ ↦ twoLayerRaw θ 0 * Real.exp (-y / ε))
      (-(1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) x := by
    convert (hasDerivAt_exp_neg_div ε x).const_mul (twoLayerRaw θ 0) using 1; ring
  have hsub : HasDerivAt (fun y : ℝ ↦ twoLayerRaw θ y - twoLayerRaw θ 0 * Real.exp (-y / ε))
      (deriv (twoLayerRaw θ) x - -(1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) x := hu.sub hexp
  convert hlin.mul hsub using 1; ring

/-- Analytical AD-free first derivative of `enrichedConvDiffPINN ε θ`:
$$\frac{d}{dx}\widetilde{u}(x;\theta) =
  \bigl(\hat{u}(x;\theta) - \hat{u}(0;\theta)e^{-x/\varepsilon}\bigr) +
  (x - 1)\Bigl(\hat{u}_x(x;\theta) + \frac{1}{\varepsilon}\hat{u}(0;\theta)e^{-x/\varepsilon}
  \Bigr).$$ -/
theorem deriv_enrichedConvDiffPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    deriv (enrichedConvDiffPINN ε θ) x =
      (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) +
        (x - 1) * (deriv (twoLayerRaw θ) x +
          (1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) :=
  (hasDerivAt_enrichedConvDiffPINN ε θ x).deriv

/-- Analytical AD-free second derivative of `enrichedConvDiffPINN ε θ`:
$$\frac{d^2}{dx^2}\widetilde{u}(x;\theta) =
  2\Bigl(\hat{u}_x(x;\theta) + \frac{1}{\varepsilon}\hat{u}(0;\theta)e^{-x/\varepsilon}\Bigr) +
  (x - 1)\Bigl(\hat{u}_{xx}(x;\theta) - \frac{1}{\varepsilon^2}\hat{u}(0;\theta)e^{-x/\varepsilon}
  \Bigr).$$ -/
theorem iteratedDeriv_two_enrichedConvDiffPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁)
    (x : ℝ) :
    iteratedDeriv 2 (enrichedConvDiffPINN ε θ) x =
      2 * (deriv (twoLayerRaw θ) x + (1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) +
        (x - 1) * (iteratedDeriv 2 (twoLayerRaw θ) x -
          (1 / ε ^ 2) * twoLayerRaw θ 0 * Real.exp (-x / ε)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext fun y ↦ (hasDerivAt_enrichedConvDiffPINN ε θ y).deriv]
  have hu : HasDerivAt (fun y : ℝ ↦ twoLayerRaw θ y) (deriv (twoLayerRaw θ) x) x :=
    (((contDiff_twoLayerRaw θ).of_le le_top).differentiable_one x).hasDerivAt
  have hdu : HasDerivAt (fun y : ℝ ↦ deriv (twoLayerRaw θ) y)
      (iteratedDeriv 2 (twoLayerRaw θ) x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (((contDiff_twoLayerRaw θ).of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).differentiable_deriv_two
      x).hasDerivAt
  have hexp0 : HasDerivAt (fun y : ℝ ↦ twoLayerRaw θ 0 * Real.exp (-y / ε))
      (-(1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) x := by
    convert (hasDerivAt_exp_neg_div ε x).const_mul (twoLayerRaw θ 0) using 1; ring
  have hexp1 : HasDerivAt (fun y : ℝ ↦ (1 / ε) * twoLayerRaw θ 0 * Real.exp (-y / ε))
      (-(1 / ε ^ 2) * twoLayerRaw θ 0 * Real.exp (-x / ε)) x := by
    convert (hasDerivAt_exp_neg_div ε x).const_mul ((1 / ε) * twoLayerRaw θ 0) using 1; ring
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  have hpart1 : HasDerivAt (fun y : ℝ ↦ twoLayerRaw θ y - twoLayerRaw θ 0 * Real.exp (-y / ε))
      (deriv (twoLayerRaw θ) x - -(1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) x := hu.sub hexp0
  have hinner : HasDerivAt
      (fun y : ℝ ↦ deriv (twoLayerRaw θ) y + (1 / ε) * twoLayerRaw θ 0 * Real.exp (-y / ε))
      (iteratedDeriv 2 (twoLayerRaw θ) x + -(1 / ε ^ 2) * twoLayerRaw θ 0 * Real.exp (-x / ε)) x :=
    hdu.add hexp1
  have htot : HasDerivAt
      (fun y ↦ (twoLayerRaw θ y - twoLayerRaw θ 0 * Real.exp (-y / ε)) +
        (y - 1) * (deriv (twoLayerRaw θ) y + (1 / ε) * twoLayerRaw θ 0 * Real.exp (-y / ε)))
      ((deriv (twoLayerRaw θ) x - -(1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) +
        (1 * (deriv (twoLayerRaw θ) x + (1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) +
          (x - 1) * (iteratedDeriv 2 (twoLayerRaw θ) x +
            -(1 / ε ^ 2) * twoLayerRaw θ 0 * Real.exp (-x / ε)))) x :=
    hpart1.add (hlin.mul hinner)
  rw [htot.deriv]; ring

/-- **Exact Singular-Cancellation Residual Identity**: for $\varepsilon > 0$, because
$e^{-x/\varepsilon}$ lies in the kernel of `convDiffOp ε`, all singular $\varepsilon^{-1}$ and
$\varepsilon^{-2}$ boundary-layer terms cancel identically from the PDE residual of
`enrichedConvDiffPINN ε θ`:
$$-\varepsilon \widetilde{u}_{xx}(x;\theta) - \widetilde{u}_x(x;\theta) - f(x) =
  -\varepsilon(x - 1)\hat{u}_{xx}(x;\theta) - (x - 1 + 2\varepsilon)\hat{u}_x(x;\theta)
  - \hat{u}(x;\theta) - \hat{u}(0;\theta)e^{-x/\varepsilon} - f(x).$$ -/
theorem convDiffOp_enrichedConvDiffPINN_sub {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (θ : TwoLayerParams N₁) (f : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε (enrichedConvDiffPINN ε θ) x - f x =
      -ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x -
        (x - 1 + 2 * ε) * deriv (twoLayerRaw θ) x -
        twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε) - f x := by
  rw [convDiffOp_apply, deriv_enrichedConvDiffPINN, iteratedDeriv_two_enrichedConvDiffPINN]
  have hne : ε ≠ 0 := hε.ne'; field_simp [hne]; ring

/-- Mean-squared interior collocation loss $\mathcal{L}(\theta, \mathcal{T})$ of the enriched
two-layer PINN `enrichedConvDiffPINN ε θ` on a finite interior point set `pts`. -/
noncomputable def enrichedConvDiffLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) : ℝ :=
  NeuralNetwork.physicsLoss (convDiffOp ε) f pts (enrichedConvDiffPINN ε θ)

/-- Definitional unfolding of `enrichedConvDiffLoss`. -/
lemma enrichedConvDiffLoss_def {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    enrichedConvDiffLoss ε f pts θ =
      NeuralNetwork.physicsLoss (convDiffOp ε) f pts (enrichedConvDiffPINN ε θ) := rfl

/-- `enrichedConvDiffLoss` is always nonnegative. -/
theorem enrichedConvDiffLoss_nonneg {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    0 ≤ enrichedConvDiffLoss ε f pts θ :=
  NeuralNetwork.physicsLoss_nonneg (convDiffOp ε) f pts (enrichedConvDiffPINN ε θ)

/-- On a nonempty finite collocation set, `enrichedConvDiffLoss` vanishes if and only if the
convection-diffusion PDE residual vanishes at every collocation point. -/
theorem enrichedConvDiffLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    enrichedConvDiffLoss ε f pts θ = 0 ↔
      ∀ i, convDiffOp ε (enrichedConvDiffPINN ε θ) (pts i) = f (pts i) :=
  NeuralNetwork.physicsLoss_eq_zero_iff (convDiffOp ε) f pts (enrichedConvDiffPINN ε θ)

/-- Homogeneous Dirichlet boundary loss of `enrichedConvDiffPINN ε θ` vanishes identically on any
boundary sample taking values in $\{0, 1\}$. -/
theorem dirichletBoundaryLoss_enrichedConvDiffPINN_eq_zero {ι_b : Type*} [Fintype ι_b] {N₁ : ℕ}
    (ε : ℝ) {pts_b : ι_b → ℝ} (hb : ∀ j, pts_b j = 0 ∨ pts_b j = 1) (θ : TwoLayerParams N₁) :
    NeuralNetwork.dirichletBoundaryLoss (fun _ ↦ (0 : ℝ)) pts_b (enrichedConvDiffPINN ε θ) = 0 := by
  rw [NeuralNetwork.dirichletBoundaryLoss_def]
  refine NeuralNetwork.boundaryLoss_eq_zero_of_exact id (fun _ ↦ (0 : ℝ)) pts_b fun j ↦ ?_
  rcases hb j with h0 | h1 <;> simp [*]

/-- **$\varepsilon$-Uniform Residual Boundedness of the Enriched Two-Layer PINN**: for every
parameter bundle $\theta : \mathrm{TwoLayerParams}\;N_1$ and every $f$ continuous on $[0, 1]$,
there exists a constant $C \ge 0$ independent of $\varepsilon$ such that
$|-\varepsilon \widetilde{u}_{xx}(x;\theta) - \widetilde{u}_x(x;\theta) - f(x)| \le C$ for all
$\varepsilon \in (0, 1]$ and all $x \in [0, 1]$. -/
theorem exists_uniform_bound_convDiff_enriched_residual {N₁ : ℕ} (θ : TwoLayerParams N₁)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ C ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |convDiffOp ε (enrichedConvDiffPINN ε θ) x - f x| ≤ C := by
  have hu0_cont : Continuous (twoLayerRaw θ) := (contDiff_twoLayerRaw θ).continuous
  have hu1_cont : Continuous (deriv (twoLayerRaw θ)) :=
    (contDiff_twoLayerRaw θ).continuous_deriv le_top
  have hu2_cont : Continuous (iteratedDeriv 2 (twoLayerRaw θ)) :=
    (contDiff_twoLayerRaw θ).continuous_iteratedDeriv 2 le_top
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu0_cont.continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu1_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hu2_cont.continuousOn
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M₀ : ℝ := max 0 B₀; let M₁ : ℝ := max 0 B₁
  let M₂ : ℝ := max 0 B₂; let Mf : ℝ := max 0 Bf
  have hM₀_nn : 0 ≤ M₀ := le_max_left _ _; have hM₁_nn : 0 ≤ M₁ := le_max_left _ _
  have hM₂_nn : 0 ≤ M₂ := le_max_left _ _; have hMf_nn : 0 ≤ Mf := le_max_left _ _
  refine ⟨M₂ + 3 * M₁ + M₀ + |twoLayerRaw θ 0| + Mf, by positivity, fun ε hε x hx ↦ ?_⟩
  rw [convDiffOp_enrichedConvDiffPINN_sub hε.1 θ f x]
  have hx0 : |twoLayerRaw θ x| ≤ M₀ := by
    rw [← Real.norm_eq_abs]; exact (hB₀ x hx).trans (le_max_right 0 B₀)
  have hx1 : |deriv (twoLayerRaw θ) x| ≤ M₁ := by
    rw [← Real.norm_eq_abs]; exact (hB₁ x hx).trans (le_max_right 0 B₁)
  have hx2 : |iteratedDeriv 2 (twoLayerRaw θ) x| ≤ M₂ := by
    rw [← Real.norm_eq_abs]; exact (hB₂ x hx).trans (le_max_right 0 B₂)
  have hxf : |f x| ≤ Mf := by
    rw [← Real.norm_eq_abs]; exact (hBf x hx).trans (le_max_right 0 Bf)
  have ht2 : |-ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x| ≤ M₂ := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hε.1]
    have hxm1 : |x - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]
    have hfac : ε * |x - 1| ≤ 1 := (mul_le_mul hε.2 hxm1 (abs_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
    exact (mul_le_mul hfac hx2 (abs_nonneg _) zero_le_one).trans_eq (one_mul M₂)
  have ht1 : |(x - 1 + 2 * ε) * deriv (twoLayerRaw θ) x| ≤ 3 * M₁ := by
    rw [abs_mul]
    have hcoeff : |x - 1 + 2 * ε| ≤ 3 := abs_le.mpr ⟨by linarith [hx.1, hε.1],
      by linarith [hx.2, hε.2]⟩
    exact mul_le_mul hcoeff hx1 (abs_nonneg _) (by norm_num)
  have htexp : |twoLayerRaw θ 0 * Real.exp (-x / ε)| ≤ |twoLayerRaw θ 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) hε.1.le))
  rw [abs_le]
  constructor <;>
    linarith [abs_le.mp ht2, abs_le.mp ht1, abs_le.mp hx0, abs_le.mp htexp, abs_le.mp hxf]

/-- **$\varepsilon$-Uniform Collocation Loss Boundedness**: for any parameter bundle
$\theta : \mathrm{TwoLayerParams}\;N_1$, continuous forcing $f$ on $[0, 1]$, and collocation grid
`pts` contained in $[0, 1]$, `enrichedConvDiffLoss ε f pts θ` is uniformly bounded for all
$\varepsilon \in (0, 1]$. -/
theorem exists_uniform_bound_enrichedConvDiffLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (θ : TwoLayerParams N₁) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {pts : ι → ℝ} (hpts : ∀ i, pts i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, enrichedConvDiffLoss ε f pts θ ≤ K := by
  obtain ⟨C, hC_nn, hC⟩ := exists_uniform_bound_convDiff_enriched_residual θ hf
  refine ⟨C ^ 2, sq_nonneg C, fun ε hε ↦ ?_⟩
  rw [enrichedConvDiffLoss_def, NeuralNetwork.physicsLoss_def]
  by_cases hcard : Fintype.card ι = 0
  · rw [hcard, Nat.cast_zero, div_zero]; exact sq_nonneg C
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [div_le_iff₀ hpos]
    calc ∑ i : ι, ‖NeuralNetwork.physicsResidual (convDiffOp ε) f
          (enrichedConvDiffPINN ε θ) (pts i)‖ ^ 2
        ≤ ∑ _i : ι, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC ε hε (pts i) (hpts i)) 2
      _ = C ^ 2 * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Papers.arxiv_2208_09145
