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

public import Papers.arxiv_2208_09145.ModifiedPINN

import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semi-Analytic Enriched PINNs for Singularly Perturbed Linear Reaction-Diffusion Equations

This module formalizes Subsection 2.2 of Gie, Hong, and Jung, *Semi-analytic PINN methods for
singularly perturbed boundary value problems* (`arXiv:2208.09145`), in Lean with standard axioms.

It develops:

1. **Singularly perturbed linear reaction-diffusion boundary value problem and maximum principle**:
   the operator `reacDiffOp` ($-\varepsilon u_{xx} + u$), classical $C^2([0, 1])$ Dirichlet
   solutions `IsReacDiffSol`, the quantitative two-point maximum principle
   `abs_le_max_of_reacDiffOp_le`, general classical existence (`reacDiffExactSol`,
   `isReacDiffSol_reacDiffExactSol`) and uniqueness (`eqOn_reacDiffExactSol_of_isReacDiffSol`) via
   variation of parameters for arbitrary continuous forcing $f$ on $[0, 1]$ and $\varepsilon > 0$,
   and the explicit constant-forcing solution `reacDiffConstOneSol` ($f \equiv 1$).
2. **Reduced limit and double boundary-layer corrector**:
   the outer limit `reacDiffLimitSol` ($u^0 = f$), the exact homogeneous boundary-layer corrector
   problem `IsReacDiffCorrectorSol` with unique classical solution `reacDiffExactCorrector`, the
   leading double-exponential asymptotic corrector `reacDiffCorrector`
   ($\varphi(x) = -u^0(0)e^{-x/\sqrt{\varepsilon}} - u^0(1)e^{-(1-x)/\sqrt{\varepsilon}}$), and
   the sharp uniform exponentially small discrepancy bound
   `abs_reacDiffExactCorrector_sub_corrector_le` bounded by
   $\max(|u^0(0)|, |u^0(1)|)e^{-1/\sqrt{\varepsilon}}$.
3. **Singular perturbation $L^2(0, 1)$ convergence estimates**:
   for every $f \in C^2([0, 1])$, existence of an $\varepsilon$-independent constant $\kappa > 0$
   such that $\|u^\varepsilon - (u^0 + \varphi)\|_{L^2(0,1)} \le \kappa \varepsilon$ and
   $\|u^\varepsilon - u^0\|_{L^2(0,1)} \le \kappa \varepsilon^{1/4}$ for all $\varepsilon > 0$
   (`exists_reacDiff_l2_convergence`, `exists_reacDiffExactSol_l2_convergence`,
   `exists_reacDiff_exactCorrector_l2_convergence`, and constant-forcing specialization
   `exists_reacDiffConstOneSol_l2_convergence`).
4. **Semi-analytic enriched two-layer PINN, printed-formula refutations, and repaired residual**:
   the double-layer enriched ansatz `enrichedReacDiffPINN`, smoothness, exact exponentially small
   boundary traces `enrichedReacDiffPINN_zero` and `enrichedReacDiffPINN_one`, explicit
   counterexamples (`not_reacDiff_paper_loss_formula_literal`,
   `not_reacDiff_paper_loss_formula_extra_factor`) refuting the printed residual identity in the
   source preprint, the sharp repaired residual identity `reacDiffOp_enrichedReacDiffPINN_sub`,
   collocation loss `enrichedReacDiffLoss` (`enrichedReacDiffLoss_nonneg`,
   `enrichedReacDiffLoss_eq_zero_iff`), and $\varepsilon$-uniform residual and loss boundedness on
   $\varepsilon \in (0, 1]$, $x \in [0, 1]$ (`exists_uniform_bound_reacDiff_enriched_residual`,
   `exists_uniform_bound_enrichedReacDiffLoss`).

## Main declarations

- `Papers.arxiv_2208_09145.reacDiffOp`, `Papers.arxiv_2208_09145.reacDiffOp_def`,
  `Papers.arxiv_2208_09145.reacDiffOp_apply`,
  `Papers.arxiv_2208_09145.reacDiffOp_eq_linearBVPOp`,
  `Papers.arxiv_2208_09145.IsReacDiffSol`, `Papers.arxiv_2208_09145.isReacDiffSol_def`,
  `Papers.arxiv_2208_09145.isReacDiffSol_iff`:
  linear reaction-diffusion operator and classical Dirichlet solution predicate.
- `Papers.arxiv_2208_09145.abs_le_max_of_reacDiffOp_le`,
  `Papers.arxiv_2208_09145.reacDiffExactSol`,
  `Papers.arxiv_2208_09145.reacDiffExactSol_def`,
  `Papers.arxiv_2208_09145.isReacDiffSol_reacDiffExactSol`,
  `Papers.arxiv_2208_09145.eqOn_reacDiffExactSol_of_isReacDiffSol`,
  `Papers.arxiv_2208_09145.reacDiffConstOneSol`,
  `Papers.arxiv_2208_09145.reacDiffConstOneSol_def`,
  `Papers.arxiv_2208_09145.isReacDiffSol_reacDiffConstOneSol`:
  classical maximum principle, variation-of-parameters existence/uniqueness, and $f \equiv 1$
  benchmark solution.
- `Papers.arxiv_2208_09145.reacDiffLimitSol`, `Papers.arxiv_2208_09145.reacDiffLimitSol_def`,
  `Papers.arxiv_2208_09145.reacDiffLimitSol_apply`,
  `Papers.arxiv_2208_09145.IsReacDiffCorrectorSol`,
  `Papers.arxiv_2208_09145.isReacDiffCorrectorSol_def`,
  `Papers.arxiv_2208_09145.isReacDiffCorrectorSol_iff`,
  `Papers.arxiv_2208_09145.reacDiffExactCorrector`,
  `Papers.arxiv_2208_09145.reacDiffExactCorrector_def`,
  `Papers.arxiv_2208_09145.isReacDiffCorrectorSol_reacDiffExactCorrector`,
  `Papers.arxiv_2208_09145.eqOn_reacDiffExactCorrector_of_isReacDiffCorrectorSol`,
  `Papers.arxiv_2208_09145.reacDiffCorrector`, `Papers.arxiv_2208_09145.reacDiffCorrector_def`,
  `Papers.arxiv_2208_09145.reacDiffCorrector_apply`,
  `Papers.arxiv_2208_09145.contDiff_reacDiffCorrector`,
  `Papers.arxiv_2208_09145.reacDiffOp_reacDiffCorrector_eq_zero`,
  `Papers.arxiv_2208_09145.abs_reacDiffExactCorrector_sub_corrector_le`:
  reduced limit, exact and leading double boundary-layer correctors, and exponential tail error.
- `Papers.arxiv_2208_09145.exists_reacDiff_l2_convergence`,
  `Papers.arxiv_2208_09145.exists_reacDiffExactSol_l2_convergence`,
  `Papers.arxiv_2208_09145.exists_reacDiff_exactCorrector_l2_convergence`,
  `Papers.arxiv_2208_09145.exists_reacDiffConstOneSol_l2_convergence`:
  $O(\varepsilon)$ corrected and $O(\varepsilon^{1/4})$ uncorrected $L^2(0, 1)$ convergence bounds.
- `Papers.arxiv_2208_09145.enrichedReacDiffPINN`,
  `Papers.arxiv_2208_09145.enrichedReacDiffPINN_def`,
  `Papers.arxiv_2208_09145.enrichedReacDiffPINN_apply`,
  `Papers.arxiv_2208_09145.contDiff_enrichedReacDiffPINN`,
  `Papers.arxiv_2208_09145.enrichedReacDiffPINN_zero`,
  `Papers.arxiv_2208_09145.enrichedReacDiffPINN_one`,
  `Papers.arxiv_2208_09145.reacDiffOp_enrichedReacDiffPINN`,
  `Papers.arxiv_2208_09145.reacDiffOp_enrichedReacDiffPINN_sub`,
  `Papers.arxiv_2208_09145.not_reacDiff_paper_loss_formula_literal`,
  `Papers.arxiv_2208_09145.not_reacDiff_paper_loss_formula_extra_factor`,
  `Papers.arxiv_2208_09145.enrichedReacDiffLoss`,
  `Papers.arxiv_2208_09145.enrichedReacDiffLoss_def`,
  `Papers.arxiv_2208_09145.enrichedReacDiffLoss_nonneg`,
  `Papers.arxiv_2208_09145.enrichedReacDiffLoss_eq_zero_iff`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_reacDiff_enriched_residual`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_enrichedReacDiffLoss`:
  enriched reaction-diffusion PINN, printed-formula refutations, repaired residual, and uniform
  stability.

## Source correspondence

From `ML_GHJ22.tex` (Subsection 2.2, lines 939–1113):

- Equation `(2.11)` and Figure 2.4:
  `reacDiffOp`, `IsReacDiffSol`, `abs_le_max_of_reacDiffOp_le`, `reacDiffExactSol`,
  `isReacDiffSol_reacDiffExactSol`, `eqOn_reacDiffExactSol_of_isReacDiffSol`,
  `reacDiffConstOneSol`, `isReacDiffSol_reacDiffConstOneSol`.
- Equation `(2.12)`:
  `reacDiffLimitSol`.
- Equations `(2.13)`–`(2.14)`:
  `IsReacDiffCorrectorSol`, `reacDiffExactCorrector`,
  `isReacDiffCorrectorSol_reacDiffExactCorrector`,
  `eqOn_reacDiffExactCorrector_of_isReacDiffCorrectorSol`, `reacDiffCorrector`,
  `contDiff_reacDiffCorrector`, `reacDiffOp_reacDiffCorrector_eq_zero`,
  `abs_reacDiffExactCorrector_sub_corrector_le`.
- Equation `(2.15)`:
  `exists_reacDiff_l2_convergence`, `exists_reacDiffExactSol_l2_convergence`,
  `exists_reacDiff_exactCorrector_l2_convergence`, `exists_reacDiffConstOneSol_l2_convergence`.
- Equations `(2.16)`–`(2.18)`:
  `enrichedReacDiffPINN`, `contDiff_enrichedReacDiffPINN`, `enrichedReacDiffPINN_zero`,
  `enrichedReacDiffPINN_one`, `reacDiffOp_enrichedReacDiffPINN`,
  `reacDiffOp_enrichedReacDiffPINN_sub`, `not_reacDiff_paper_loss_formula_literal`,
  `not_reacDiff_paper_loss_formula_extra_factor`, `enrichedReacDiffLoss`,
  `enrichedReacDiffLoss_nonneg`, `enrichedReacDiffLoss_eq_zero_iff`,
  `exists_uniform_bound_reacDiff_enriched_residual`,
  `exists_uniform_bound_enrichedReacDiffLoss`.

## Formalization notes

In Subsection 2.2, Equations `(2.17)`–`(2.18)` (`\label{e:loss_PINNs_mod_rea-dif}`, lines
1064–1087) write the interior residual of `(2.11)` for the
enriched ansatz $\widetilde{u}(x;\theta) = \hat{u}(x;\theta) -
\hat{u}(0;\theta)e^{-x/\sqrt{\varepsilon}} - \hat{u}(1;\theta)e^{-(1-x)/\sqrt{\varepsilon}}$ as
$-\varepsilon \widetilde{u}_{xx} - \widetilde{u} - f = -\varepsilon (x - 1)\hat{u}_{xx}(x;\theta)
- \hat{u}(x;\theta) - f$, carrying over both a minus sign on the zeroth-order reaction term and the
factor $(x - 1)$ from the convection-diffusion ansatz `(2.8)`–`(2.10)`. Neither the literal equality
(`not_reacDiff_paper_loss_formula_literal`) nor the $(x - 1)$-weighted formula for the actual
reaction-diffusion residual $-\varepsilon \widetilde{u}_{xx} + \widetilde{u} - f$
(`not_reacDiff_paper_loss_formula_extra_factor`) holds on the single-neuron sigmoid benchmark with
$\varepsilon = 10^{-4}$ and $f \equiv 1$. Because both exponential layer profiles satisfy
$-\varepsilon \psi_{xx} + \psi = 0$, the exact residual identity is
$-\varepsilon \widetilde{u}_{xx}(x;\theta) + \widetilde{u}(x;\theta) - f(x) =
-\varepsilon \hat{u}_{xx}(x;\theta) + \hat{u}(x;\theta) - f(x)$
(`reacDiffOp_enrichedReacDiffPINN_sub`). See `Papers/arxiv_2208_09145/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2208_09145

open scoped BigOperators ContDiff

/-! ### 1. Singularly Perturbed Linear Reaction-Diffusion BVP and Maximum Principle -/

/-- Singularly perturbed 1D linear reaction-diffusion differential operator
$-\varepsilon u_{xx}(x) + u(x)$. -/
noncomputable def reacDiffOp (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -ε * iteratedDeriv 2 u x + u x

/-- Definitional unfolding of `reacDiffOp`. -/
lemma reacDiffOp_def (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    reacDiffOp ε u x = -ε * iteratedDeriv 2 u x + u x := rfl

/-- Pointwise evaluation of `reacDiffOp`. -/
@[simp, grind =]
lemma reacDiffOp_apply (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    reacDiffOp ε u x = -ε * iteratedDeriv 2 u x + u x := rfl

/-- Compatibility between `reacDiffOp ε` and the general constant-coefficient operator
`linearBVPOp ε 0 1`. -/
theorem reacDiffOp_eq_linearBVPOp (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    reacDiffOp ε u x = linearBVPOp ε 0 1 u x := by
  simp [linearBVPOp_apply]

/-- Classical $C^2([0, 1])$ solution predicate for the singularly perturbed linear
reaction-diffusion Dirichlet boundary value problem $-\varepsilon u_{xx} + u = f(x)$ on $(0, 1)$
with $u(0) = 0$ and $u(1) = 0$. -/
def IsReacDiffSol (ε : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, reacDiffOp ε u x = f x) ∧
    u 0 = 0 ∧ u 1 = 0

/-- Definitional unfolding of `IsReacDiffSol`. -/
lemma isReacDiffSol_def (ε : ℝ) (f u : ℝ → ℝ) :
    IsReacDiffSol ε f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, reacDiffOp ε u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Logical characterization of `IsReacDiffSol`. -/
@[simp, grind =]
lemma isReacDiffSol_iff (ε : ℝ) (f u : ℝ → ℝ) :
    IsReacDiffSol ε f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, reacDiffOp ε u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

private lemma contDiffOn_two_hasDerivAt_Ioo {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt u (deriv u x) x :=
  ((hu.differentiableOn (by decide)).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt

private lemma contDiffOn_two_deriv_hasDerivAt_Ioo {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((((hu.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt

private lemma iteratedDeriv_two_neg_eq (w : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ -w y) x = -iteratedDeriv 2 w x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y ↦ -w y) = fun y ↦ -deriv w y := funext fun _ ↦ deriv.neg
  rw [hd1, show deriv (fun y ↦ -deriv w y) x = -deriv (deriv w) x from deriv.neg]

private lemma reacDiffOp_neg_eq (ε : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    reacDiffOp ε (fun y ↦ -w y) x = -reacDiffOp ε w x := by
  rw [reacDiffOp_def, reacDiffOp_def, iteratedDeriv_two_neg_eq]
  ring

private lemma iteratedDeriv_two_sub_Ioo {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hv : ContDiffOn ℝ 2 v (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun y ↦ u y - v y) x = iteratedDeriv 2 u x - iteratedDeriv 2 v x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y ↦ u y - v y) =ᶠ[nhds x] fun y ↦ deriv u y - deriv v y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ((contDiffOn_two_hasDerivAt_Ioo hu hy).sub (contDiffOn_two_hasDerivAt_Ioo hv hy)).deriv
  rw [hd1.deriv_eq]
  exact ((contDiffOn_two_deriv_hasDerivAt_Ioo hu hx).sub
    (contDiffOn_two_deriv_hasDerivAt_Ioo hv hx)).deriv

private lemma reacDiffOp_sub_Ioo (ε : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hv : ContDiffOn ℝ 2 v (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    reacDiffOp ε (fun y ↦ u y - v y) x = reacDiffOp ε u x - reacDiffOp ε v x := by
  rw [reacDiffOp_def, reacDiffOp_def, reacDiffOp_def, iteratedDeriv_two_sub_Ioo hu hv hx]
  ring

private lemma iteratedDeriv_two_add_Ioo {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hv : ContDiffOn ℝ 2 v (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (fun y ↦ u y + v y) x = iteratedDeriv 2 u x + iteratedDeriv 2 v x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y ↦ u y + v y) =ᶠ[nhds x] fun y ↦ deriv u y + deriv v y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact ((contDiffOn_two_hasDerivAt_Ioo hu hy).add (contDiffOn_two_hasDerivAt_Ioo hv hy)).deriv
  rw [hd1.deriv_eq]
  exact ((contDiffOn_two_deriv_hasDerivAt_Ioo hu hx).add
    (contDiffOn_two_deriv_hasDerivAt_Ioo hv hx)).deriv

private lemma reacDiffOp_add_Ioo (ε : ℝ) {u v : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) (hv : ContDiffOn ℝ 2 v (Set.Icc 0 1))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    reacDiffOp ε (fun y ↦ u y + v y) x = reacDiffOp ε u x + reacDiffOp ε v x := by
  rw [reacDiffOp_def, reacDiffOp_def, reacDiffOp_def, iteratedDeriv_two_add_Ioo hu hv hx]
  ring

private lemma le_max_of_reacDiffOp_le {ε B M : ℝ} (hε : 0 < ε)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc 0 1))
    (h0 : w 0 ≤ B) (h1 : w 1 ≤ B)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, reacDiffOp ε w x ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, w x ≤ max B M := by
  intro x hx
  by_contra hgt
  push Not at hgt
  obtain ⟨x₀, hx₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ hw.continuousOn
  have hwx₀ : max B M < w x₀ := lt_of_lt_of_le hgt (hmax hx)
  have hB_lt : B < w x₀ := lt_of_le_of_lt (le_max_left B M) hwx₀
  have hM_lt : M < w x₀ := lt_of_le_of_lt (le_max_right B M) hwx₀
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by linarith [h ▸ h0],
     lt_of_le_of_ne hx₀.2 fun h ↦ by linarith [h ▸ h1]⟩
  have hloc : IsLocalMax w x₀ := hmax.isLocalMax (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)
  have hev : ∀ᶠ y in nhds x₀, HasDerivAt w (deriv w y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_Ioo] with y hy
    exact contDiffOn_two_hasDerivAt_Ioo hw hy
  have hd2_nonpos : iteratedDeriv 2 w x₀ ≤ 0 :=
    (ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax hloc hev
      (contDiffOn_two_deriv_hasDerivAt_Ioo hw hx₀_Ioo)).2
  have hge : w x₀ ≤ reacDiffOp ε w x₀ := by
    rw [reacDiffOp_def]
    nlinarith
  linarith [hode x₀ hx₀_Ioo]

/-- **Classical Maximum Principle for `-ε w'' + w`**: if $w \in C^2([0, 1])$ satisfies
$|w(0)| \le B$, $|w(1)| \le B$, and $|-\varepsilon w_{xx}(x) + w(x)| \le M$ on $(0, 1)$ with
$\varepsilon > 0$, then $|w(x)| \le \max(B, M)$ for all $x \in [0, 1]$. -/
theorem abs_le_max_of_reacDiffOp_le {ε B M : ℝ} (hε : 0 < ε)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc 0 1))
    (h0 : |w 0| ≤ B) (h1 : |w 1| ≤ B)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |reacDiffOp ε w x| ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |w x| ≤ max B M := by
  intro x hx
  refine abs_le.mpr ⟨?_, le_max_of_reacDiffOp_le hε hw ((le_abs_self _).trans h0)
    ((le_abs_self _).trans h1) (fun y hy ↦ (le_abs_self _).trans (hode y hy)) x hx⟩
  have hneg := le_max_of_reacDiffOp_le hε hw.neg
    ((neg_le_abs _).trans h0) ((neg_le_abs _).trans h1)
    (fun y hy ↦ by rw [reacDiffOp_neg_eq]; exact (neg_le_abs _).trans (hode y hy)) x hx
  linarith

/-! #### Variation-of-Parameters Existence, Uniqueness, and Constant-Forcing Benchmark -/

private lemma hasDerivAt_exp_neg_div_sqrt (ε x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y / Real.sqrt ε))
      (-(Real.sqrt ε)⁻¹ * Real.exp (-x / Real.sqrt ε)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -y / Real.sqrt ε) (-(Real.sqrt ε)⁻¹) x := by
    convert ((hasDerivAt_id' x).neg).div_const (Real.sqrt ε) using 1
    ring
  convert hlin.exp using 1
  ring

private lemma hasDerivAt_exp_neg_one_sub_div_sqrt (ε x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(1 - y) / Real.sqrt ε))
      ((Real.sqrt ε)⁻¹ * Real.exp (-(1 - x) / Real.sqrt ε)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -(1 - y) / Real.sqrt ε) (Real.sqrt ε)⁻¹ x := by
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    convert (hsub.neg).div_const (Real.sqrt ε) using 1
    ring
  convert hlin.exp using 1
  ring

private lemma contDiff_exp_neg_div_sqrt (ε : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (-x / Real.sqrt ε)) := by fun_prop

private lemma contDiff_exp_neg_one_sub_div_sqrt (ε : ℝ) :
    ContDiff ℝ ⊤ (fun x : ℝ ↦ Real.exp (-(1 - x) / Real.sqrt ε)) := by fun_prop

private lemma iteratedDeriv_two_linear_comb_exp_sqrt (ε c₁ c₂ x : ℝ) :
    iteratedDeriv 2
      (fun y : ℝ ↦ c₁ * Real.exp (-y / Real.sqrt ε) +
        c₂ * Real.exp (-(1 - y) / Real.sqrt ε)) x =
      ((Real.sqrt ε)⁻¹) ^ 2 *
        (c₁ * Real.exp (-x / Real.sqrt ε) + c₂ * Real.exp (-(1 - x) / Real.sqrt ε)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv
      (fun y : ℝ ↦ c₁ * Real.exp (-y / Real.sqrt ε) +
        c₂ * Real.exp (-(1 - y) / Real.sqrt ε)) =
      fun y ↦ c₁ * (-(Real.sqrt ε)⁻¹ * Real.exp (-y / Real.sqrt ε)) +
        c₂ * ((Real.sqrt ε)⁻¹ * Real.exp (-(1 - y) / Real.sqrt ε)) :=
    funext fun y ↦ (((hasDerivAt_exp_neg_div_sqrt ε y).const_mul c₁).add
      ((hasDerivAt_exp_neg_one_sub_div_sqrt ε y).const_mul c₂)).deriv
  rw [hd1]
  have hd2 := (((hasDerivAt_exp_neg_div_sqrt ε x).const_mul (-(Real.sqrt ε)⁻¹)).const_mul c₁).add
    (((hasDerivAt_exp_neg_one_sub_div_sqrt ε x).const_mul (Real.sqrt ε)⁻¹).const_mul c₂)
  convert hd2.deriv using 1; ring

private lemma reacDiffOp_linear_comb_exp_sqrt {ε : ℝ} (hε : 0 < ε) (c₁ c₂ x : ℝ) :
    reacDiffOp ε
      (fun y : ℝ ↦ c₁ * Real.exp (-y / Real.sqrt ε) +
        c₂ * Real.exp (-(1 - y) / Real.sqrt ε)) x = 0 := by
  rw [reacDiffOp_def, iteratedDeriv_two_linear_comb_exp_sqrt]
  have hsq : ε * ((Real.sqrt ε)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hε.le, mul_inv_cancel₀ hε.ne']
  linear_combination -(c₁ * Real.exp (-x / Real.sqrt ε) +
    c₂ * Real.exp (-(1 - x) / Real.sqrt ε)) * hsq

/-- Exact homogeneous Dirichlet boundary solver on $[0, 1]$ for $-\varepsilon \psi_{xx} + \psi = 0$
attaining prescribed endpoint values $\psi(0) = a$ and $\psi(1) = b$. -/
private noncomputable def reacDiffHomSol (ε a b x : ℝ) : ℝ :=
  let q := Real.exp (-1 / Real.sqrt ε)
  ((a - b * q) / (1 - q ^ 2)) * Real.exp (-x / Real.sqrt ε) +
    ((b - a * q) / (1 - q ^ 2)) * Real.exp (-(1 - x) / Real.sqrt ε)

private lemma one_sub_exp_neg_inv_sqrt_sq_pos {ε : ℝ} (hε : 0 < ε) :
    0 < 1 - (Real.exp (-1 / Real.sqrt ε)) ^ 2 := by
  have hneg : -1 / Real.sqrt ε < 0 := div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr hε)
  nlinarith [Real.exp_lt_one_iff.mpr hneg, Real.exp_pos (-1 / Real.sqrt ε)]

private lemma contDiff_reacDiffHomSol (ε a b : ℝ) :
    ContDiff ℝ ⊤ (reacDiffHomSol ε a b) := by
  change ContDiff ℝ ⊤ (fun x ↦
    ((a - b * Real.exp (-1 / Real.sqrt ε)) / (1 - (Real.exp (-1 / Real.sqrt ε)) ^ 2)) *
      Real.exp (-x / Real.sqrt ε) +
    ((b - a * Real.exp (-1 / Real.sqrt ε)) / (1 - (Real.exp (-1 / Real.sqrt ε)) ^ 2)) *
      Real.exp (-(1 - x) / Real.sqrt ε))
  exact (contDiff_const.mul (contDiff_exp_neg_div_sqrt ε)).add
    (contDiff_const.mul (contDiff_exp_neg_one_sub_div_sqrt ε))

private lemma reacDiffOp_reacDiffHomSol {ε : ℝ} (hε : 0 < ε) (a b x : ℝ) :
    reacDiffOp ε (reacDiffHomSol ε a b) x = 0 :=
  reacDiffOp_linear_comb_exp_sqrt hε _ _ x

private lemma hom_lin_zero {q : ℝ} (hq : 1 - q ^ 2 ≠ 0) (a b : ℝ) :
    ((a - b * q) / (1 - q ^ 2)) * 1 + ((b - a * q) / (1 - q ^ 2)) * q = a := by
  field_simp [hq]; ring

private lemma hom_lin_one {q : ℝ} (hq : 1 - q ^ 2 ≠ 0) (a b : ℝ) :
    ((a - b * q) / (1 - q ^ 2)) * q + ((b - a * q) / (1 - q ^ 2)) * 1 = b := by
  field_simp [hq]; ring

private lemma reacDiffHomSol_zero {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    reacDiffHomSol ε a b 0 = a := by
  change ((a - b * Real.exp (-1 / Real.sqrt ε)) / (1 - (Real.exp (-1 / Real.sqrt ε)) ^ 2)) *
      Real.exp (-0 / Real.sqrt ε) +
    ((b - a * Real.exp (-1 / Real.sqrt ε)) / (1 - (Real.exp (-1 / Real.sqrt ε)) ^ 2)) *
      Real.exp (-(1 - 0) / Real.sqrt ε) = a
  rw [neg_zero, zero_div, Real.exp_zero, sub_zero]
  exact hom_lin_zero (one_sub_exp_neg_inv_sqrt_sq_pos hε).ne' a b

private lemma reacDiffHomSol_one {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    reacDiffHomSol ε a b 1 = b := by
  change ((a - b * Real.exp (-1 / Real.sqrt ε)) / (1 - (Real.exp (-1 / Real.sqrt ε)) ^ 2)) *
      Real.exp (-1 / Real.sqrt ε) +
    ((b - a * Real.exp (-1 / Real.sqrt ε)) / (1 - (Real.exp (-1 / Real.sqrt ε)) ^ 2)) *
      Real.exp (-(1 - 1) / Real.sqrt ε) = b
  rw [sub_self, neg_zero, zero_div, Real.exp_zero]
  exact hom_lin_one (one_sub_exp_neg_inv_sqrt_sq_pos hε).ne' a b

/-- Variation-of-parameters particular integral on $[0, 1]$ for $-\varepsilon u_{xx} + u = f$. -/
private noncomputable def reacDiffPartInt (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let μ := (Real.sqrt ε)⁻¹
  (μ / 2) * (Real.exp (-μ * x) * (∫ t in (0 : ℝ)..x, Real.exp (μ * t) * f t) +
    Real.exp (μ * x) * (∫ t in x..1, Real.exp (-μ * t) * f t))

private noncomputable def reacDiffPartIntDeriv (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let μ := (Real.sqrt ε)⁻¹
  (μ ^ 2 / 2) * (-Real.exp (-μ * x) * (∫ t in (0 : ℝ)..x, Real.exp (μ * t) * f t) +
    Real.exp (μ * x) * (∫ t in x..1, Real.exp (-μ * t) * f t))

private lemma hasDerivWithinAt_exp_const_mul (c x : ℝ) :
    HasDerivWithinAt (fun y : ℝ ↦ Real.exp (c * y)) (c * Real.exp (c * x)) (Set.Icc 0 1) x := by
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ c * y) c (Set.Icc 0 1) x := by
    simpa using (hasDerivWithinAt_id x (Set.Icc 0 1)).const_mul c
  convert hlin.exp using 1; ring

private lemma exp_neg_mul_mul_exp (μ x : ℝ) :
    Real.exp (-μ * x) * Real.exp (μ * x) = 1 := by
  rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

private lemma reacDiffPartInt_hasDerivWithinAt_integrals (μ : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ ∫ t in (0 : ℝ)..y, Real.exp (μ * t) * f t)
      (Real.exp (μ * x) * f x) (Set.Icc 0 1) x ∧
    HasDerivWithinAt (fun y ↦ ∫ t in y..1, Real.exp (-μ * t) * f t)
      (-(Real.exp (-μ * x) * f x)) (Set.Icc 0 1) x := by
  have : Fact (x ∈ Set.Icc (0 : ℝ) 1) := ⟨hx⟩
  have hf₁ : ContinuousOn (fun t ↦ Real.exp (μ * t) * f t) (Set.Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  have hf₂ : ContinuousOn (fun t ↦ Real.exp (-μ * t) * f t) (Set.Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf
  exact ⟨intervalIntegral.integral_hasDerivWithinAt_right
      (hf₁.mono (Set.uIcc_of_le hx.1 ▸ Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
      (hf₁.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf₁ x hx),
    intervalIntegral.integral_hasDerivWithinAt_left
      (hf₂.mono (Set.uIcc_of_le hx.2 ▸ Set.Icc_subset_Icc_left hx.1)).intervalIntegrable
      (hf₂.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hf₂ x hx)⟩

private lemma hasDerivWithinAt_reacDiffPartInt (ε : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (reacDiffPartInt ε f) (reacDiffPartIntDeriv ε f x) (Set.Icc 0 1) x := by
  let μ := (Real.sqrt ε)⁻¹
  obtain ⟨hI₁, hI₂⟩ := reacDiffPartInt_hasDerivWithinAt_integrals μ hf hx
  convert (((hasDerivWithinAt_exp_const_mul (-μ) x).mul hI₁).add
    ((hasDerivWithinAt_exp_const_mul μ x).mul hI₂)).const_mul (μ / 2) using 1
  · funext y; rfl
  · change μ ^ 2 / 2 * (-Real.exp (-μ * x) * (∫ t in (0 : ℝ)..x, Real.exp (μ * t) * f t) +
        Real.exp (μ * x) * (∫ t in x..1, Real.exp (-μ * t) * f t)) = _
    ring

private lemma hasDerivWithinAt_reacDiffPartIntDeriv {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (reacDiffPartIntDeriv ε f)
      (ε⁻¹ * (reacDiffPartInt ε f x - f x)) (Set.Icc 0 1) x := by
  let μ := (Real.sqrt ε)⁻¹
  obtain ⟨hI₁, hI₂⟩ := reacDiffPartInt_hasDerivWithinAt_integrals μ hf hx
  have he₁ : HasDerivWithinAt (fun y : ℝ ↦ -Real.exp (-μ * y))
      (μ * Real.exp (-μ * x)) (Set.Icc 0 1) x := by
    convert (hasDerivWithinAt_exp_const_mul (-μ) x).neg using 1; ring
  have hμsq : μ ^ 2 = ε⁻¹ := by dsimp [μ]; rw [inv_pow, Real.sq_sqrt hε.le]
  convert ((he₁.mul hI₁).add ((hasDerivWithinAt_exp_const_mul μ x).mul hI₂)).const_mul
    (μ ^ 2 / 2) using 1
  · funext y; rfl
  · change ε⁻¹ * (μ / 2 * (Real.exp (-μ * x) * (∫ t in (0 : ℝ)..x, Real.exp (μ * t) * f t) +
        Real.exp (μ * x) * (∫ t in x..1, Real.exp (-μ * t) * f t)) - f x) = _
    rw [← hμsq]
    dsimp [μ]
    linear_combination ((Real.sqrt ε)⁻¹ ^ 2 * f x) * exp_neg_mul_mul_exp (Real.sqrt ε)⁻¹ x

private lemma contDiffOn_two_reacDiffPartInt {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 (reacDiffPartInt ε f) (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hcont_up : ContinuousOn (reacDiffPartInt ε f) (Set.Icc 0 1) := fun x hx ↦
    (hasDerivWithinAt_reacDiffPartInt ε hf hx).continuousWithinAt
  have hcont_rhs : ContinuousOn (fun x ↦ ε⁻¹ * (reacDiffPartInt ε f x - f x)) (Set.Icc 0 1) :=
    continuousOn_const.mul (hcont_up.sub hf)
  have hcd1 : ContDiffOn ℝ 1 (reacDiffPartIntDeriv ε f) (Set.Icc 0 1) :=
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun _ hx ↦ (hasDerivWithinAt_reacDiffPartIntDeriv hε hf hx).differentiableWithinAt,
       hcont_rhs.congr fun _ hx ↦
         (hasDerivWithinAt_reacDiffPartIntDeriv hε hf hx).derivWithin (hud _ hx)⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hasDerivWithinAt_reacDiffPartInt ε hf hx).differentiableWithinAt,
    fun htop ↦ by simp at htop,
    hcd1.congr fun _ hx ↦ (hasDerivWithinAt_reacDiffPartInt ε hf hx).derivWithin (hud _ hx)⟩

private lemma reacDiffOp_reacDiffPartInt {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    reacDiffOp ε (reacDiffPartInt ε f) x = f x := by
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hd1 : Set.EqOn (derivWithin (reacDiffPartInt ε f) (Set.Icc 0 1))
      (reacDiffPartIntDeriv ε f) (Set.Icc 0 1) :=
    fun _ hy ↦ (hasDerivWithinAt_reacDiffPartInt ε hf hy).derivWithin (hud _ hy)
  have hd2_within : iteratedDerivWithin 2 (reacDiffPartInt ε f) (Set.Icc 0 1) x =
      ε⁻¹ * (reacDiffPartInt ε f x - f x) := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one, derivWithin_congr hd1 (hd1 hx_Icc)]
    exact (hasDerivWithinAt_reacDiffPartIntDeriv hε hf hx_Icc).derivWithin (hud x hx_Icc)
  have hd2 : iteratedDeriv 2 (reacDiffPartInt ε f) x =
      ε⁻¹ * (reacDiffPartInt ε f x - f x) := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv hud
      ((contDiffOn_two_reacDiffPartInt hε hf).contDiffAt (Icc_mem_nhds hx.1 hx.2)) hx_Icc]
    exact hd2_within
  rw [reacDiffOp_def, hd2]
  field_simp [hε.ne']
  ring

/-- Variation-of-parameters exact classical solution $u^\varepsilon$ on $[0, 1]$ of the singularly
perturbed reaction-diffusion boundary value problem $-\varepsilon u_{xx} + u = f(x)$ on $(0, 1)$
with $u(0) = u(1) = 0$. -/
noncomputable def reacDiffExactSol (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  let μ := (Real.sqrt ε)⁻¹
  let q := Real.exp (-1 / Real.sqrt ε)
  let up := fun y ↦
    (μ / 2) * (Real.exp (-μ * y) * (∫ t in (0 : ℝ)..y, Real.exp (μ * t) * f t) +
      Real.exp (μ * y) * (∫ t in y..1, Real.exp (-μ * t) * f t))
  up x - (((up 0 - up 1 * q) / (1 - q ^ 2)) * Real.exp (-x / Real.sqrt ε) +
    ((up 1 - up 0 * q) / (1 - q ^ 2)) * Real.exp (-(1 - x) / Real.sqrt ε))

/-- Definitional unfolding of `reacDiffExactSol`. -/
lemma reacDiffExactSol_def (ε : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    reacDiffExactSol ε f x =
      let μ := (Real.sqrt ε)⁻¹
      let q := Real.exp (-1 / Real.sqrt ε)
      let up := fun y ↦
        (μ / 2) * (Real.exp (-μ * y) * (∫ t in (0 : ℝ)..y, Real.exp (μ * t) * f t) +
          Real.exp (μ * y) * (∫ t in y..1, Real.exp (-μ * t) * f t))
      up x - (((up 0 - up 1 * q) / (1 - q ^ 2)) * Real.exp (-x / Real.sqrt ε) +
        ((up 1 - up 0 * q) / (1 - q ^ 2)) * Real.exp (-(1 - x) / Real.sqrt ε)) := rfl

private lemma reacDiffExactSol_eq_partInt_sub_hom (ε : ℝ) (f : ℝ → ℝ) :
    reacDiffExactSol ε f = fun x ↦
      reacDiffPartInt ε f x -
        reacDiffHomSol ε (reacDiffPartInt ε f 0) (reacDiffPartInt ε f 1) x := rfl

/-- **Classical Existence for the Reaction-Diffusion Dirichlet Problem**: for every
$\varepsilon > 0$ and every $f$ continuous on $[0, 1]$, `reacDiffExactSol ε f` belongs to
$C^2([0, 1])$ and solves $-\varepsilon u_{xx} + u = f$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
theorem isReacDiffSol_reacDiffExactSol {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsReacDiffSol ε f (reacDiffExactSol ε f) := by
  rw [reacDiffExactSol_eq_partInt_sub_hom]
  have hup : ContDiffOn ℝ 2 (reacDiffPartInt ε f) (Set.Icc 0 1) :=
    contDiffOn_two_reacDiffPartInt hε hf
  have hhom : ContDiffOn ℝ 2
      (reacDiffHomSol ε (reacDiffPartInt ε f 0) (reacDiffPartInt ε f 1)) (Set.Icc 0 1) :=
    ((contDiff_reacDiffHomSol _ _ _).of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).contDiffOn
  refine ⟨hup.sub hhom, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [reacDiffOp_sub_Ioo ε hup hhom hx, reacDiffOp_reacDiffPartInt hε hf hx,
      reacDiffOp_reacDiffHomSol hε, sub_zero]
  · dsimp only
    rw [reacDiffHomSol_zero hε, sub_self]
  · dsimp only
    rw [reacDiffHomSol_one hε, sub_self]

/-- **Classical Uniqueness for the Reaction-Diffusion Dirichlet Problem**: for $\varepsilon > 0$
and $f$ continuous on $[0, 1]$, any solution $u$ satisfying `IsReacDiffSol ε f u` agrees with
`reacDiffExactSol ε f` throughout $[0, 1]$. -/
theorem eqOn_reacDiffExactSol_of_isReacDiffSol {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hu : IsReacDiffSol ε f u) :
    Set.EqOn u (reacDiffExactSol ε f) (Set.Icc 0 1) := by
  obtain ⟨huC2, hu_ode, hu0, hu1⟩ := hu
  obtain ⟨hexC2, hex_ode, hex0, hex1⟩ := isReacDiffSol_reacDiffExactSol hε hf
  intro x hx
  have hzero := abs_le_max_of_reacDiffOp_le (B := 0) (M := 0) hε (huC2.sub hexC2)
    (by simp [hu0, hex0]) (by simp [hu1, hex1])
    (fun y hy ↦ by
      change |reacDiffOp ε (fun z ↦ u z - reacDiffExactSol ε f z) y| ≤ 0
      rw [reacDiffOp_sub_Ioo ε huC2 hexC2 hy, hu_ode y hy, hex_ode y hy, sub_self, abs_zero])
    x hx
  rw [max_self] at hzero
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- Explicit closed-form solution
$u^\varepsilon(x) = 1 - \frac{e^{-x/\sqrt{\varepsilon}} + e^{-(1-x)/\sqrt{\varepsilon}}}
{1 + e^{-1/\sqrt{\varepsilon}}}$ for constant unit forcing $f \equiv 1$. -/
noncomputable def reacDiffConstOneSol (ε x : ℝ) : ℝ :=
  1 - (Real.exp (-x / Real.sqrt ε) + Real.exp (-(1 - x) / Real.sqrt ε)) /
    (1 + Real.exp (-1 / Real.sqrt ε))

/-- Definitional unfolding of `reacDiffConstOneSol`. -/
lemma reacDiffConstOneSol_def (ε x : ℝ) :
    reacDiffConstOneSol ε x =
      1 - (Real.exp (-x / Real.sqrt ε) + Real.exp (-(1 - x) / Real.sqrt ε)) /
        (1 + Real.exp (-1 / Real.sqrt ε)) := rfl

/-- For every $\varepsilon > 0$, `reacDiffConstOneSol ε` is the classical solution of
$-\varepsilon u_{xx} + u = 1$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
theorem isReacDiffSol_reacDiffConstOneSol {ε : ℝ} (hε : 0 < ε) :
    IsReacDiffSol ε (fun _ ↦ 1) (reacDiffConstOneSol ε) := by
  let c : ℝ := -(1 + Real.exp (-1 / Real.sqrt ε))⁻¹
  have hc_pos : 1 + Real.exp (-1 / Real.sqrt ε) ≠ 0 := by positivity
  have hfun : reacDiffConstOneSol ε = fun x ↦ 1 +
      (c * Real.exp (-x / Real.sqrt ε) + c * Real.exp (-(1 - x) / Real.sqrt ε)) := by
    ext x
    dsimp [reacDiffConstOneSol, c]
    ring
  have hcombC2 : ContDiff ℝ ⊤
      (fun x ↦ c * Real.exp (-x / Real.sqrt ε) + c * Real.exp (-(1 - x) / Real.sqrt ε)) :=
    (contDiff_const.mul (contDiff_exp_neg_div_sqrt ε)).add
      (contDiff_const.mul (contDiff_exp_neg_one_sub_div_sqrt ε))
  have hsmooth : ContDiff ℝ ⊤ (reacDiffConstOneSol ε) := by
    rw [hfun]
    exact contDiff_const.add hcombC2
  refine ⟨(hsmooth.of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).contDiffOn, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [hfun, reacDiffOp_add_Ioo ε contDiffOn_const
      (hcombC2.of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).contDiffOn hx,
      reacDiffOp_linear_comb_exp_sqrt hε c c x, add_zero, reacDiffOp_def,
      iteratedDeriv_succ, iteratedDeriv_one]
    simp
  · rw [reacDiffConstOneSol_def]
    simp only [neg_zero, zero_div, Real.exp_zero, sub_zero, div_self hc_pos, sub_self]
  · rw [reacDiffConstOneSol_def]
    simp only [sub_self, neg_zero, zero_div, Real.exp_zero]
    rw [add_comm (Real.exp (-1 / Real.sqrt ε)) 1, div_self hc_pos, sub_self]

/-! ### 2. Reduced Limit and Double Boundary-Layer Corrector -/

/-- Reduced outer limit $u^0 = f$ obtained by setting $\varepsilon = 0$ in
$-\varepsilon u^\varepsilon_{xx} + u^\varepsilon = f$. -/
def reacDiffLimitSol (f : ℝ → ℝ) : ℝ → ℝ := f

/-- Definitional unfolding of `reacDiffLimitSol`. -/
lemma reacDiffLimitSol_def (f : ℝ → ℝ) : reacDiffLimitSol f = f := rfl

/-- Pointwise evaluation of `reacDiffLimitSol`. -/
@[simp, grind =]
lemma reacDiffLimitSol_apply (f : ℝ → ℝ) (x : ℝ) : reacDiffLimitSol f x = f x := rfl

/-- Classical $C^2([0, 1])$ solution predicate for the exact reaction-diffusion boundary-layer
corrector equation $-\varepsilon \varphi_{xx} + \varphi = 0$ on $(0, 1)$ with boundary traces
$\varphi(0) = -u^0(0)$ and $\varphi(1) = -u^0(1)$. -/
def IsReacDiffCorrectorSol (ε : ℝ) (u₀ φ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, reacDiffOp ε φ x = 0) ∧
    φ 0 = -u₀ 0 ∧ φ 1 = -u₀ 1

/-- Definitional unfolding of `IsReacDiffCorrectorSol`. -/
lemma isReacDiffCorrectorSol_def (ε : ℝ) (u₀ φ : ℝ → ℝ) :
    IsReacDiffCorrectorSol ε u₀ φ ↔
      ContDiffOn ℝ 2 φ (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, reacDiffOp ε φ x = 0) ∧
        φ 0 = -u₀ 0 ∧ φ 1 = -u₀ 1 := Iff.rfl

/-- Logical characterization of `IsReacDiffCorrectorSol`. -/
@[simp, grind =]
lemma isReacDiffCorrectorSol_iff (ε : ℝ) (u₀ φ : ℝ → ℝ) :
    IsReacDiffCorrectorSol ε u₀ φ ↔
      ContDiffOn ℝ 2 φ (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, reacDiffOp ε φ x = 0) ∧
        φ 0 = -u₀ 0 ∧ φ 1 = -u₀ 1 := Iff.rfl

/-- Exact classical solution of the boundary-layer corrector boundary value problem
$-\varepsilon \varphi_{xx} + \varphi = 0$ on $(0, 1)$ with $\varphi(0) = -u^0(0)$ and
$\varphi(1) = -u^0(1)$. -/
noncomputable def reacDiffExactCorrector (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  let q := Real.exp (-1 / Real.sqrt ε)
  (((-u₀ 0) - (-u₀ 1) * q) / (1 - q ^ 2)) * Real.exp (-x / Real.sqrt ε) +
    (((-u₀ 1) - (-u₀ 0) * q) / (1 - q ^ 2)) * Real.exp (-(1 - x) / Real.sqrt ε)

/-- Definitional unfolding of `reacDiffExactCorrector`. -/
lemma reacDiffExactCorrector_def (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    reacDiffExactCorrector ε u₀ x =
      let q := Real.exp (-1 / Real.sqrt ε)
      (((-u₀ 0) - (-u₀ 1) * q) / (1 - q ^ 2)) * Real.exp (-x / Real.sqrt ε) +
        (((-u₀ 1) - (-u₀ 0) * q) / (1 - q ^ 2)) * Real.exp (-(1 - x) / Real.sqrt ε) := rfl

private lemma reacDiffExactCorrector_eq_hom (ε : ℝ) (u₀ : ℝ → ℝ) :
    reacDiffExactCorrector ε u₀ = reacDiffHomSol ε (-u₀ 0) (-u₀ 1) := rfl

/-- For every $\varepsilon > 0$ and $u^0 : \mathbb{R} \to \mathbb{R}$,
`reacDiffExactCorrector ε u₀` solves `IsReacDiffCorrectorSol ε u₀`. -/
theorem isReacDiffCorrectorSol_reacDiffExactCorrector {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ → ℝ) :
    IsReacDiffCorrectorSol ε u₀ (reacDiffExactCorrector ε u₀) := by
  rw [reacDiffExactCorrector_eq_hom]
  exact ⟨((contDiff_reacDiffHomSol ε (-u₀ 0) (-u₀ 1)).of_le
      (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).contDiffOn,
   fun x _ ↦ reacDiffOp_reacDiffHomSol hε (-u₀ 0) (-u₀ 1) x,
   reacDiffHomSol_zero hε (-u₀ 0) (-u₀ 1),
   reacDiffHomSol_one hε (-u₀ 0) (-u₀ 1)⟩

/-- Uniqueness for `IsReacDiffCorrectorSol`: for $\varepsilon > 0$, any solution $\varphi$ agrees
with `reacDiffExactCorrector ε u₀` throughout $[0, 1]$. -/
theorem eqOn_reacDiffExactCorrector_of_isReacDiffCorrectorSol {ε : ℝ} (hε : 0 < ε)
    {u₀ φ : ℝ → ℝ} (hφ : IsReacDiffCorrectorSol ε u₀ φ) :
    Set.EqOn φ (reacDiffExactCorrector ε u₀) (Set.Icc 0 1) := by
  obtain ⟨hφC2, hφ_ode, hφ0, hφ1⟩ := hφ
  obtain ⟨hexC2, hex_ode, hex0, hex1⟩ := isReacDiffCorrectorSol_reacDiffExactCorrector hε u₀
  intro x hx
  have hzero := abs_le_max_of_reacDiffOp_le (B := 0) (M := 0) hε (hφC2.sub hexC2)
    (by simp [hφ0, hex0]) (by simp [hφ1, hex1])
    (fun y hy ↦ by
      change |reacDiffOp ε (fun z ↦ φ z - reacDiffExactCorrector ε u₀ z) y| ≤ 0
      rw [reacDiffOp_sub_Ioo ε hφC2 hexC2 hy, hφ_ode y hy, hex_ode y hy, sub_self, abs_zero])
    x hx
  rw [max_self] at hzero
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-- Leading double boundary-layer asymptotic corrector
$\varphi(x) = -u^0(0)e^{-x/\sqrt{\varepsilon}} - u^0(1)e^{-(1-x)/\sqrt{\varepsilon}}$. -/
noncomputable def reacDiffCorrector (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -u₀ 0 * Real.exp (-x / Real.sqrt ε) - u₀ 1 * Real.exp (-(1 - x) / Real.sqrt ε)

/-- Definitional unfolding of `reacDiffCorrector`. -/
lemma reacDiffCorrector_def (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    reacDiffCorrector ε u₀ x =
      -u₀ 0 * Real.exp (-x / Real.sqrt ε) - u₀ 1 * Real.exp (-(1 - x) / Real.sqrt ε) := rfl

/-- Pointwise evaluation of `reacDiffCorrector`. -/
@[simp, grind =]
lemma reacDiffCorrector_apply (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    reacDiffCorrector ε u₀ x =
      -u₀ 0 * Real.exp (-x / Real.sqrt ε) - u₀ 1 * Real.exp (-(1 - x) / Real.sqrt ε) := rfl

private lemma reacDiffCorrector_eq_linear_comb (ε : ℝ) (u₀ : ℝ → ℝ) :
    reacDiffCorrector ε u₀ = fun x ↦
      (-u₀ 0) * Real.exp (-x / Real.sqrt ε) + (-u₀ 1) * Real.exp (-(1 - x) / Real.sqrt ε) := by
  ext x
  rw [reacDiffCorrector_def]
  ring

/-- `reacDiffCorrector ε u₀` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_reacDiffCorrector (ε : ℝ) (u₀ : ℝ → ℝ) :
    ContDiff ℝ ⊤ (reacDiffCorrector ε u₀) := by
  rw [reacDiffCorrector_eq_linear_comb]
  exact (contDiff_const.mul (contDiff_exp_neg_div_sqrt ε)).add
    (contDiff_const.mul (contDiff_exp_neg_one_sub_div_sqrt ε))

/-- For $\varepsilon > 0$, `reacDiffCorrector ε u₀` satisfies the homogeneous reaction-diffusion
equation $-\varepsilon \varphi_{xx} + \varphi = 0$ identically on $\mathbb{R}$. -/
theorem reacDiffOp_reacDiffCorrector_eq_zero {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ → ℝ) (x : ℝ) :
    reacDiffOp ε (reacDiffCorrector ε u₀) x = 0 := by
  rw [reacDiffCorrector_eq_linear_comb]
  exact reacDiffOp_linear_comb_exp_sqrt hε (-u₀ 0) (-u₀ 1) x

/-- **Sharp Exponentially Small Error Bound for the Asymptotic Corrector**: for $\varepsilon > 0$
and $x \in [0, 1]$, the exact corrector `reacDiffExactCorrector ε u₀` differs from the leading
double-exponential profile `reacDiffCorrector ε u₀` by at most
$\max(|u^0(0)|, |u^0(1)|)e^{-1/\sqrt{\varepsilon}}$. -/
theorem abs_reacDiffExactCorrector_sub_corrector_le {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |reacDiffExactCorrector ε u₀ x - reacDiffCorrector ε u₀ x| ≤
      max (|u₀ 0|) (|u₀ 1|) * Real.exp (-1 / Real.sqrt ε) := by
  let B : ℝ := max (|u₀ 0|) (|u₀ 1|) * Real.exp (-1 / Real.sqrt ε)
  have hB : 0 ≤ B := mul_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (Real.exp_pos _).le
  obtain ⟨hexC2, hex_ode, hex0, hex1⟩ := isReacDiffCorrectorSol_reacDiffExactCorrector hε u₀
  have hcorC2 : ContDiffOn ℝ 2 (reacDiffCorrector ε u₀) (Set.Icc 0 1) :=
    ((contDiff_reacDiffCorrector ε u₀).of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).contDiffOn
  have h0 : |reacDiffExactCorrector ε u₀ 0 - reacDiffCorrector ε u₀ 0| ≤ B := by
    rw [hex0, reacDiffCorrector_apply]
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
    rw [show -u₀ 0 - (-u₀ 0 - u₀ 1 * Real.exp (-1 / Real.sqrt ε)) =
        u₀ 1 * Real.exp (-1 / Real.sqrt ε) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  have h1 : |reacDiffExactCorrector ε u₀ 1 - reacDiffCorrector ε u₀ 1| ≤ B := by
    rw [hex1, reacDiffCorrector_apply]
    simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [show -u₀ 1 - (-u₀ 0 * Real.exp (-1 / Real.sqrt ε) - u₀ 1) =
        u₀ 0 * Real.exp (-1 / Real.sqrt ε) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hmax := abs_le_max_of_reacDiffOp_le hε (hexC2.sub hcorC2) h0 h1
    (fun y hy ↦ by
      change |reacDiffOp ε (fun z ↦
        reacDiffExactCorrector ε u₀ z - reacDiffCorrector ε u₀ z) y| ≤ 0
      rw [reacDiffOp_sub_Ioo ε hexC2 hcorC2 hy, hex_ode y hy,
        reacDiffOp_reacDiffCorrector_eq_zero hε u₀ y, sub_self, abs_zero])
    x hx
  rwa [max_eq_left hB] at hmax

/-! ### 3. Singular Perturbation $L^2(0, 1)$ Convergence Estimates -/

private lemma rpow_quarter_pow_four {ε : ℝ} (hε : 0 < ε) :
    (ε ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
  norm_num

private lemma sqrt_half_sqrt_le_rpow_quarter {ε : ℝ} (hε : 0 < ε) :
    Real.sqrt (Real.sqrt ε / 2) ≤ ε ^ ((1 : ℝ) / 4) := by
  let r : ℝ := ε ^ ((1 : ℝ) / 4)
  have hr : 0 < r := Real.rpow_pos_of_pos hε _
  have hr4 : r ^ 4 = ε := rpow_quarter_pow_four hε
  have hsqrt : Real.sqrt ε = r ^ 2 := by
    rw [← hr4, show r ^ 4 = (r ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg r)]
  have hle : Real.sqrt ε / 2 ≤ r ^ 2 := by
    rw [hsqrt]
    nlinarith [sq_nonneg r]
  exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq hr.le)

private lemma self_le_rpow_quarter_of_le_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε ≤ ε ^ ((1 : ℝ) / 4) := by
  let r : ℝ := ε ^ ((1 : ℝ) / 4)
  have hr : 0 < r := Real.rpow_pos_of_pos hε _
  have hr4 : r ^ 4 = ε := rpow_quarter_pow_four hε
  have hr_le_one : r ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hr2 : 1 < r ^ 2 := by nlinarith
    have : 1 < r ^ 4 := by nlinarith
    linarith
  have hr2_le : r ^ 2 ≤ r := by nlinarith
  have hr4_le : r ^ 4 ≤ r ^ 2 := by nlinarith [sq_nonneg r]
  linarith

private lemma one_le_rpow_quarter_of_one_lt {ε : ℝ} (hε : 0 < ε) (hε1 : 1 < ε) :
    1 ≤ ε ^ ((1 : ℝ) / 4) := by
  let r : ℝ := ε ^ ((1 : ℝ) / 4)
  have hr : 0 < r := Real.rpow_pos_of_pos hε _
  have hr4 : r ^ 4 = ε := rpow_quarter_pow_four hε
  by_contra hlt
  push Not at hlt
  have hr2 : r ^ 2 < 1 := by nlinarith
  have : r ^ 4 < 1 := by nlinarith [sq_nonneg r]
  linarith

private lemma l2NormUnit_reacDiffCorrector_le {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ → ℝ) :
    l2NormUnit (reacDiffCorrector ε u₀) ≤
      (|u₀ 0| + |u₀ 1|) * ε ^ ((1 : ℝ) / 4) := by
  let g₁ : ℝ → ℝ := fun x ↦ (-u₀ 0) * Real.exp (-x / Real.sqrt ε)
  let g₂ : ℝ → ℝ := fun x ↦ (-u₀ 1) * Real.exp (-(1 - x) / Real.sqrt ε)
  have hsum : reacDiffCorrector ε u₀ = g₁ + g₂ := by
    ext x
    dsimp [g₁, g₂]
    ring
  have hg₁ : MeasureTheory.MemLp g₁ 2 unitIntervalMeasure :=
    memLp_unitInterval_of_continuousOn
      ((continuous_const.mul (contDiff_exp_neg_div_sqrt ε).continuous).continuousOn)
  have hg₂ : MeasureTheory.MemLp g₂ 2 unitIntervalMeasure :=
    memLp_unitInterval_of_continuousOn
      ((continuous_const.mul (contDiff_exp_neg_one_sub_div_sqrt ε).continuous).continuousOn)
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hb₁ : l2NormUnit g₁ ≤ |u₀ 0| * ε ^ ((1 : ℝ) / 4) := by
    dsimp [g₁]
    rw [l2NormUnit_const_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left
      ((l2NormUnit_exp_neg_div_le hsqrt_pos).trans (sqrt_half_sqrt_le_rpow_quarter hε))
      (abs_nonneg _)
  have hb₂ : l2NormUnit g₂ ≤ |u₀ 1| * ε ^ ((1 : ℝ) / 4) := by
    dsimp [g₂]
    rw [l2NormUnit_const_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left
      ((l2NormUnit_exp_neg_one_sub_div_le hsqrt_pos).trans (sqrt_half_sqrt_le_rpow_quarter hε))
      (abs_nonneg _)
  rw [hsum]
  exact (l2NormUnit_add_le hg₁ hg₂).trans (by linarith)

/-- **Singular Perturbation $L^2(0, 1)$ Convergence for Linear Reaction-Diffusion**: for every
$f \in C^2([0, 1])$, there exists an $\varepsilon$-independent constant $\kappa > 0$ such that for
all $\varepsilon > 0$ and every classical solution $u^\varepsilon$ of `IsReacDiffSol ε f`,
$\|u^\varepsilon - (u^0 + \varphi)\|_{L^2(0,1)} \le \kappa \varepsilon$ and
$\|u^\varepsilon - u^0\|_{L^2(0,1)} \le \kappa \varepsilon^{1/4}$, where $u^0 = f$ and $\varphi$ is
the double boundary-layer corrector `reacDiffCorrector ε u^0`. -/
theorem exists_reacDiff_l2_convergence {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, IsReacDiffSol ε f u →
      l2NormUnit (fun x ↦ u x -
        (reacDiffLimitSol f x + reacDiffCorrector ε (reacDiffLimitSol f) x)) ≤ κ * ε ∧
      l2NormUnit (fun x ↦ u x - reacDiffLimitSol f x) ≤ κ * ε ^ ((1 : ℝ) / 4) := by
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hf2_cont : ContinuousOn (iteratedDerivWithin 2 f (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hf.continuousOn_iteratedDerivWithin le_rfl hud
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2_cont
  let M₀ : ℝ := max C₀ 0
  let M₂ : ℝ := max C₂ 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right C₀ 0
  have hM₂_nn : 0 ≤ M₂ := le_max_right C₂ 0
  have hf_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ M₀ := fun x hx ↦
    (Real.norm_eq_abs (f x) ▸ hC₀ x hx).trans (le_max_left C₀ 0)
  have hf2_le : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |iteratedDeriv 2 f x| ≤ M₂ := fun x hx ↦ by
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    have heq := iteratedDerivWithin_eq_iteratedDeriv hud
      (hf.contDiffAt (Icc_mem_nhds hx.1 hx.2)) hx_Icc
    rw [← heq]
    exact (Real.norm_eq_abs _ ▸ hC₂ x hx_Icc).trans (le_max_left C₂ 0)
  let K₁ : ℝ := max (2 * M₀) M₂
  have hK₁_nn : 0 ≤ K₁ := le_trans hM₂_nn (le_max_right _ _)
  let κ : ℝ := K₁ + 2 * M₀ + 1
  have hκ_pos : 0 < κ := by positivity
  refine ⟨κ, hκ_pos, fun {ε} hε {u} hu ↦ ?_⟩
  obtain ⟨huC2, hu_ode, hu0, hu1⟩ := hu
  let φ : ℝ → ℝ := reacDiffCorrector ε (reacDiffLimitSol f)
  let w : ℝ → ℝ := fun x ↦ u x - (reacDiffLimitSol f x + φ x)
  have hφC2 : ContDiffOn ℝ 2 φ (Set.Icc 0 1) :=
    ((contDiff_reacDiffCorrector ε (reacDiffLimitSol f)).of_le
      (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).contDiffOn
  have hwC2 : ContDiffOn ℝ 2 w (Set.Icc 0 1) := huC2.sub (hf.add hφC2)
  have hw0 : |w 0| ≤ (2 * M₀) * ε := by
    dsimp [w, φ]
    rw [hu0]
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
    rw [show (0 : ℝ) - (f 0 + (-f 0 - f 1 * Real.exp (-1 / Real.sqrt ε))) =
        f 1 * Real.exp (-1 / Real.sqrt ε) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |f 1| * Real.exp (-1 / Real.sqrt ε)
          ≤ M₀ * (2 * ε) := mul_le_mul (hf_le 1 ⟨zero_le_one, le_rfl⟩)
            (exp_neg_inv_sqrt_le_two_mul hε) (Real.exp_pos _).le hM₀_nn
      _ = (2 * M₀) * ε := by ring
  have hw1 : |w 1| ≤ (2 * M₀) * ε := by
    dsimp [w, φ]
    rw [hu1]
    simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    rw [show (0 : ℝ) - (f 1 + (-f 0 * Real.exp (-1 / Real.sqrt ε) - f 1)) =
        f 0 * Real.exp (-1 / Real.sqrt ε) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |f 0| * Real.exp (-1 / Real.sqrt ε)
          ≤ M₀ * (2 * ε) := mul_le_mul (hf_le 0 ⟨le_rfl, zero_le_one⟩)
            (exp_neg_inv_sqrt_le_two_mul hε) (Real.exp_pos _).le hM₀_nn
      _ = (2 * M₀) * ε := by ring
  have hw_ode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |reacDiffOp ε w x| ≤ M₂ * ε := fun x hx ↦ by
    change |reacDiffOp ε (fun y ↦ u y - (f y + φ y)) x| ≤ M₂ * ε
    rw [reacDiffOp_sub_Ioo ε huC2 (hf.add hφC2) hx,
      reacDiffOp_add_Ioo ε hf hφC2 hx, hu_ode x hx,
      reacDiffOp_reacDiffCorrector_eq_zero hε (reacDiffLimitSol f) x, add_zero, reacDiffOp_def,
      show f x - (-ε * iteratedDeriv 2 f x + f x) = ε * iteratedDeriv 2 f x by ring,
      abs_mul, abs_of_pos hε, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf2_le x hx) hε.le
  have hw_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |w x| ≤ K₁ * ε := fun x hx ↦ by
    have hmax := abs_le_max_of_reacDiffOp_le hε hwC2 hw0 hw1 hw_ode x hx
    have hmul_max : max (2 * M₀ * ε) (M₂ * ε) = K₁ * ε := by
      dsimp [K₁]
      rcases le_total (2 * M₀) M₂ with hle | hge
      · rw [max_eq_right hle, max_eq_right (mul_le_mul_of_nonneg_right hle hε.le)]
      · rw [max_eq_left hge, max_eq_left (mul_le_mul_of_nonneg_right hge hε.le)]
    exact hmax.trans_eq hmul_max
  have hl2_w : l2NormUnit w ≤ K₁ * ε :=
    l2NormUnit_le_of_forall_abs_le hwC2.continuousOn (by positivity) hw_pt
  refine ⟨hl2_w.trans (mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) hε.le), ?_⟩
  rcases le_or_gt ε 1 with hε1 | hε1
  · have hdecomp : (fun x ↦ u x - reacDiffLimitSol f x) = w + φ := by
      ext x
      dsimp [w, φ]
      ring
    have hl2_φ : l2NormUnit φ ≤ (2 * M₀) * ε ^ ((1 : ℝ) / 4) := by
      refine (l2NormUnit_reacDiffCorrector_le hε (reacDiffLimitSol f)).trans ?_
      have h01 : |f 0| + |f 1| ≤ 2 * M₀ := by
        linarith [hf_le 0 ⟨le_rfl, zero_le_one⟩, hf_le 1 ⟨zero_le_one, le_rfl⟩]
      exact mul_le_mul_of_nonneg_right h01 (Real.rpow_pos_of_pos hε _).le
    have hl2_w_q : l2NormUnit w ≤ K₁ * ε ^ ((1 : ℝ) / 4) :=
      hl2_w.trans (mul_le_mul_of_nonneg_left (self_le_rpow_quarter_of_le_one hε hε1) hK₁_nn)
    rw [hdecomp]
    have htri := l2NormUnit_add_le (memLp_unitInterval_of_continuousOn hwC2.continuousOn)
      (memLp_unitInterval_of_continuousOn hφC2.continuousOn)
    have hr_pos : 0 < ε ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hε _
    calc
      l2NormUnit (w + φ) ≤ K₁ * ε ^ ((1 : ℝ) / 4) + (2 * M₀) * ε ^ ((1 : ℝ) / 4) := by
        linarith
      _ = (K₁ + 2 * M₀) * ε ^ ((1 : ℝ) / 4) := by ring
      _ ≤ κ * ε ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) hr_pos.le
  · have hu_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ M₀ := fun x hx ↦ by
      have hmax := abs_le_max_of_reacDiffOp_le (B := M₀) (M := M₀) hε huC2
        (by simpa [hu0] using hM₀_nn) (by simpa [hu1] using hM₀_nn)
        (fun y hy ↦ by rw [hu_ode y hy]; exact hf_le y (Set.Ioo_subset_Icc_self hy)) x hx
      rwa [max_self] at hmax
    have hdiff_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x - reacDiffLimitSol f x| ≤ 2 * M₀ :=
      fun x hx ↦ by
        rw [reacDiffLimitSol_apply]
        exact (abs_sub _ _).trans (by linarith [hu_pt x hx, hf_le x hx])
    have hl2_diff : l2NormUnit (fun x ↦ u x - reacDiffLimitSol f x) ≤ 2 * M₀ :=
      l2NormUnit_le_of_forall_abs_le (huC2.continuousOn.sub hf.continuousOn)
        (by positivity) hdiff_pt
    have hr_ge : 1 ≤ ε ^ ((1 : ℝ) / 4) := one_le_rpow_quarter_of_one_lt hε hε1
    calc
      l2NormUnit (fun x ↦ u x - reacDiffLimitSol f x)
          ≤ (2 * M₀) * 1 := by linarith
      _ ≤ (2 * M₀) * ε ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_left hr_ge (by positivity)
      _ ≤ κ * ε ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right (by dsimp [κ]; linarith) (by positivity)

/-- **Singular Perturbation $L^2(0, 1)$ Convergence for `reacDiffExactSol`**: for every
$f \in C^2([0, 1])$, there exists $\kappa > 0$ independent of $\varepsilon$ such that for all
$\varepsilon > 0$, the exact solution `reacDiffExactSol ε f` satisfies both the $O(\varepsilon)$
corrected and $O(\varepsilon^{1/4})$ uncorrected $L^2(0, 1)$ convergence bounds. -/
theorem exists_reacDiffExactSol_l2_convergence {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε →
      l2NormUnit (fun x ↦ reacDiffExactSol ε f x -
        (reacDiffLimitSol f x + reacDiffCorrector ε (reacDiffLimitSol f) x)) ≤ κ * ε ∧
      l2NormUnit (fun x ↦ reacDiffExactSol ε f x - reacDiffLimitSol f x) ≤
        κ * ε ^ ((1 : ℝ) / 4) := by
  obtain ⟨κ, hκ, hconv⟩ := exists_reacDiff_l2_convergence hf
  exact ⟨κ, hκ, fun hε ↦ hconv hε (isReacDiffSol_reacDiffExactSol hε hf.continuousOn)⟩

/-- **Singular Perturbation $L^2(0, 1)$ Convergence with Exact Corrector
`reacDiffExactCorrector`**: for every $f \in C^2([0, 1])$, replacing the asymptotic corrector
`reacDiffCorrector` by the exact homogeneous corrector `reacDiffExactCorrector` preserves the
$O(\varepsilon)$ $L^2(0, 1)$ convergence rate uniformly for all $\varepsilon > 0$. -/
theorem exists_reacDiff_exactCorrector_l2_convergence {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {u : ℝ → ℝ}, IsReacDiffSol ε f u →
      l2NormUnit (fun x ↦ u x -
        (reacDiffLimitSol f x + reacDiffExactCorrector ε (reacDiffLimitSol f) x)) ≤ κ * ε := by
  obtain ⟨κ₀, hκ₀, hconv⟩ := exists_reacDiff_l2_convergence hf
  let C_b : ℝ := max (|f 0|) (|f 1|)
  have hCb_nn : 0 ≤ C_b := le_trans (abs_nonneg _) (le_max_left _ _)
  refine ⟨κ₀ + 2 * C_b, by positivity, fun {ε} hε {u} hu ↦ ?_⟩
  let g₁ : ℝ → ℝ := fun x ↦ u x -
    (reacDiffLimitSol f x + reacDiffCorrector ε (reacDiffLimitSol f) x)
  let g₂ : ℝ → ℝ := fun x ↦
    reacDiffCorrector ε (reacDiffLimitSol f) x - reacDiffExactCorrector ε (reacDiffLimitSol f) x
  have hsum : (fun x ↦ u x -
      (reacDiffLimitSol f x + reacDiffExactCorrector ε (reacDiffLimitSol f) x)) = g₁ + g₂ := by
    ext x
    dsimp [g₁, g₂]
    ring
  have hg₁_cont : ContinuousOn g₁ (Set.Icc 0 1) :=
    hu.1.continuousOn.sub (hf.continuousOn.add
      (contDiff_reacDiffCorrector ε (reacDiffLimitSol f)).continuous.continuousOn)
  have hg₂_cont : ContinuousOn g₂ (Set.Icc 0 1) :=
    (contDiff_reacDiffCorrector ε (reacDiffLimitSol f)).continuous.continuousOn.sub
      (isReacDiffCorrectorSol_reacDiffExactCorrector hε (reacDiffLimitSol f)).1.continuousOn
  have hg₂_pt : ∀ x ∈ Set.Icc (0 : ℝ) 1, |g₂ x| ≤ (2 * C_b) * ε := fun x hx ↦ by
    dsimp [g₂]
    rw [abs_sub_comm]
    calc
      |reacDiffExactCorrector ε (reacDiffLimitSol f) x -
          reacDiffCorrector ε (reacDiffLimitSol f) x|
          ≤ C_b * Real.exp (-1 / Real.sqrt ε) :=
            abs_reacDiffExactCorrector_sub_corrector_le hε (reacDiffLimitSol f) hx
      _ ≤ C_b * (2 * ε) := mul_le_mul_of_nonneg_left (exp_neg_inv_sqrt_le_two_mul hε) hCb_nn
      _ = (2 * C_b) * ε := by ring
  have hl2_g₂ : l2NormUnit g₂ ≤ (2 * C_b) * ε :=
    l2NormUnit_le_of_forall_abs_le hg₂_cont (by positivity) hg₂_pt
  have hl2_g₁ : l2NormUnit g₁ ≤ κ₀ * ε := (hconv hε hu).1
  rw [hsum]
  have htri := l2NormUnit_add_le (memLp_unitInterval_of_continuousOn hg₁_cont)
    (memLp_unitInterval_of_continuousOn hg₂_cont)
  linarith

/-- **Concrete Benchmark Instantiation ($f \equiv 1$)**: `reacDiffConstOneSol` satisfies the
$O(\varepsilon)$ corrected and $O(\varepsilon^{1/4})$ uncorrected $L^2(0, 1)$ singular perturbation
estimates for all $\varepsilon > 0$. -/
theorem exists_reacDiffConstOneSol_l2_convergence :
    ∃ κ > 0, ∀ {ε : ℝ}, 0 < ε →
      l2NormUnit (fun x ↦ reacDiffConstOneSol ε x -
        (1 + reacDiffCorrector ε (fun _ ↦ 1) x)) ≤ κ * ε ∧
      l2NormUnit (fun x ↦ reacDiffConstOneSol ε x - 1) ≤ κ * ε ^ ((1 : ℝ) / 4) := by
  obtain ⟨κ, hκ, hconv⟩ := exists_reacDiff_l2_convergence (f := fun _ ↦ 1) contDiffOn_const
  exact ⟨κ, hκ, fun hε ↦ hconv hε (isReacDiffSol_reacDiffConstOneSol hε)⟩

/-! ### 4. Semi-Analytic Enriched 2-Layer PINN, Refutations, and Repaired Residual -/

/-- Semi-analytic double boundary-layer enriched two-layer sigmoid PINN ansatz
$\widetilde{u}(x;\theta) = \hat{u}(x;\theta) - \hat{u}(0;\theta)e^{-x/\sqrt{\varepsilon}}
- \hat{u}(1;\theta)e^{-(1-x)/\sqrt{\varepsilon}}$ for the singularly perturbed linear
reaction-diffusion problem. -/
noncomputable def enrichedReacDiffPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) : ℝ :=
  twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / Real.sqrt ε) -
    twoLayerRaw θ 1 * Real.exp (-(1 - x) / Real.sqrt ε)

/-- Definitional unfolding of `enrichedReacDiffPINN`. -/
lemma enrichedReacDiffPINN_def {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    enrichedReacDiffPINN ε θ x =
      twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / Real.sqrt ε) -
        twoLayerRaw θ 1 * Real.exp (-(1 - x) / Real.sqrt ε) := rfl

/-- Pointwise evaluation of `enrichedReacDiffPINN`. -/
@[simp, grind =]
lemma enrichedReacDiffPINN_apply {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    enrichedReacDiffPINN ε θ x =
      twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / Real.sqrt ε) -
        twoLayerRaw θ 1 * Real.exp (-(1 - x) / Real.sqrt ε) := rfl

private lemma enrichedReacDiffPINN_eq_add_corrector {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    enrichedReacDiffPINN ε θ = fun x ↦
      twoLayerRaw θ x + reacDiffCorrector ε (twoLayerRaw θ) x := by
  ext x
  rw [enrichedReacDiffPINN_def, reacDiffCorrector_def]
  ring

/-- For every $\varepsilon \in \mathbb{R}$ and parameter bundle `θ : TwoLayerParams N₁`,
`enrichedReacDiffPINN ε θ` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_enrichedReacDiffPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    ContDiff ℝ ⊤ (enrichedReacDiffPINN ε θ) := by
  rw [enrichedReacDiffPINN_eq_add_corrector]
  exact (contDiff_twoLayerRaw θ).add (contDiff_reacDiffCorrector ε (twoLayerRaw θ))

/-- Exponentially small left boundary trace of `enrichedReacDiffPINN`:
$\widetilde{u}(0;\theta) = -\hat{u}(1;\theta)e^{-1/\sqrt{\varepsilon}}$. -/
@[grind =]
theorem enrichedReacDiffPINN_zero {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    enrichedReacDiffPINN ε θ 0 = -twoLayerRaw θ 1 * Real.exp (-1 / Real.sqrt ε) := by
  rw [enrichedReacDiffPINN_def]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, sub_zero]
  ring

/-- Exponentially small right boundary trace of `enrichedReacDiffPINN`:
$\widetilde{u}(1;\theta) = -\hat{u}(0;\theta)e^{-1/\sqrt{\varepsilon}}$. -/
@[grind =]
theorem enrichedReacDiffPINN_one {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    enrichedReacDiffPINN ε θ 1 = -twoLayerRaw θ 0 * Real.exp (-1 / Real.sqrt ε) := by
  rw [enrichedReacDiffPINN_def]
  simp only [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

private lemma iteratedDeriv_two_add_smooth {u v : ℝ → ℝ}
    (hu : ContDiff ℝ ⊤ u) (hv : ContDiff ℝ ⊤ v) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ u y + v y) x = iteratedDeriv 2 u x + iteratedDeriv 2 v x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun y ↦ u y + v y) = fun y ↦ deriv u y + deriv v y :=
    funext fun y ↦ (((hu.of_le le_top).differentiable_one y).hasDerivAt.add
      ((hv.of_le le_top).differentiable_one y).hasDerivAt).deriv
  rw [hd1]
  have hdu : DifferentiableAt ℝ (deriv u) x :=
    (hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).differentiable_deriv_two x
  have hdv : DifferentiableAt ℝ (deriv v) x :=
    (hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ ⊤)).differentiable_deriv_two x
  exact (hdu.hasDerivAt.add hdv.hasDerivAt).deriv

/-- **Exact Operator Cancellation for `enrichedReacDiffPINN`**: for $\varepsilon > 0$ and all
$x \in \mathbb{R}$, both exponential boundary-layer terms belong to
$\ker(-\varepsilon\partial_x^2 + 1)$, so
$\mathrm{reacDiffOp}\;\varepsilon\;(\mathrm{enrichedReacDiffPINN}\;\varepsilon\;\theta)\;x =
-\varepsilon \hat{u}_{xx}(x;\theta) + \hat{u}(x;\theta)$. -/
theorem reacDiffOp_enrichedReacDiffPINN {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (θ : TwoLayerParams N₁) (x : ℝ) :
    reacDiffOp ε (enrichedReacDiffPINN ε θ) x =
      -ε * iteratedDeriv 2 (twoLayerRaw θ) x + twoLayerRaw θ x := by
  rw [enrichedReacDiffPINN_eq_add_corrector, reacDiffOp_def,
    iteratedDeriv_two_add_smooth (contDiff_twoLayerRaw θ)
      (contDiff_reacDiffCorrector ε (twoLayerRaw θ)) x]
  have hcor := reacDiffOp_reacDiffCorrector_eq_zero hε (twoLayerRaw θ) x
  rw [reacDiffOp_def] at hcor
  linarith

/-- **Sharp Repaired Residual Identity**: for $\varepsilon > 0$, arbitrary forcing
$f : \mathbb{R} \to \mathbb{R}$, parameter bundle `θ : TwoLayerParams N₁`, and $x \in \mathbb{R}$,
the interior residual of `enrichedReacDiffPINN ε θ` equals
$-\varepsilon \hat{u}_{xx}(x;\theta) + \hat{u}(x;\theta) - f(x)$ without any $(x - 1)$ factor. -/
theorem reacDiffOp_enrichedReacDiffPINN_sub {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : ℝ → ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    reacDiffOp ε (enrichedReacDiffPINN ε θ) x - f x =
      -ε * iteratedDeriv 2 (twoLayerRaw θ) x + twoLayerRaw θ x - f x := by
  rw [reacDiffOp_enrichedReacDiffPINN hε θ x]

private lemma twoLayerRaw_unit_single (x : ℝ) :
    twoLayerRaw (⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩ : TwoLayerParams 1) x = Real.sigmoid x := by
  rw [twoLayerRaw_def, Fin.sum_univ_one]
  ring_nf

private lemma iteratedDeriv_two_sigmoid_neg_of_pos {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 Real.sigmoid x < 0 := by
  rw [Real.iteratedDeriv_two_sigmoid_eq]
  have hs_pos : 0 < Real.sigmoid x := Real.sigmoid_pos x
  have hs_lt1 : 0 < 1 - Real.sigmoid x := sub_pos.mpr (Real.sigmoid_lt_one x)
  have hs_gt_half : (1 / 2 : ℝ) < Real.sigmoid x := by
    have h0 : Real.sigmoid 0 = 1 / 2 := by
      rw [Real.sigmoid_zero]
      norm_num
    rw [← h0]
    exact Real.sigmoid_lt hx
  have h12_neg : 1 - 2 * Real.sigmoid x < 0 := by linarith
  exact mul_neg_of_pos_of_neg (mul_pos hs_pos hs_lt1) h12_neg

/-- **Counterexample (Literal Formula Discrepancy)**: on the benchmark parameters
$\varepsilon = 10^{-4} > 0$, $f \equiv 1$, single-neuron sigmoid network
$\theta = (1, 1, 0) : \mathrm{TwoLayerParams}\;1$, and interior point $x = 1/2 \in (0, 1)$, the
printed literal identity $-\varepsilon \widetilde{u}_{xx} - \widetilde{u} - f =
-\varepsilon(x - 1)\hat{u}_{xx} - \hat{u} - f$ is false. -/
theorem not_reacDiff_paper_loss_formula_literal :
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 4
    let f : ℝ → ℝ := fun _ ↦ 1
    let θ : TwoLayerParams 1 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩
    let x : ℝ := 1 / 2
    0 < ε ∧ x ∈ Set.Ioo (0 : ℝ) 1 ∧
      -ε * iteratedDeriv 2 (enrichedReacDiffPINN ε θ) x - enrichedReacDiffPINN ε θ x - f x ≠
        -ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x - twoLayerRaw θ x - f x := by
  let ε : ℝ := (10 : ℝ)⁻¹ ^ 4
  let f : ℝ → ℝ := fun _ ↦ 1
  let θ : TwoLayerParams 1 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩
  let x : ℝ := 1 / 2
  have hε : 0 < ε := by positivity
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [x]
  change 0 < ε ∧ x ∈ Set.Ioo (0 : ℝ) 1 ∧
    -ε * iteratedDeriv 2 (enrichedReacDiffPINN ε θ) x - enrichedReacDiffPINN ε θ x - f x ≠
      -ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x - twoLayerRaw θ x - f x
  refine ⟨hε, hx, fun heq ↦ ?_⟩
  have hop : -ε * iteratedDeriv 2 (enrichedReacDiffPINN ε θ) x =
      -ε * iteratedDeriv 2 (twoLayerRaw θ) x + twoLayerRaw θ x - enrichedReacDiffPINN ε θ x := by
    have h := reacDiffOp_enrichedReacDiffPINN hε θ x
    rw [reacDiffOp_def] at h
    linarith
  have hdef := enrichedReacDiffPINN_def ε θ x
  have hx_sub : x - 1 = -(1 / 2 : ℝ) := by norm_num [x]
  rw [hop, hdef, hx_sub] at heq
  have hdiff : -(3 / 2 : ℝ) * ε * iteratedDeriv 2 (twoLayerRaw θ) x +
      2 * twoLayerRaw θ 0 * Real.exp (-x / Real.sqrt ε) +
      2 * twoLayerRaw θ 1 * Real.exp (-(1 - x) / Real.sqrt ε) = 0 := by
    calc
      -(3 / 2 : ℝ) * ε * iteratedDeriv 2 (twoLayerRaw θ) x +
          2 * twoLayerRaw θ 0 * Real.exp (-x / Real.sqrt ε) +
          2 * twoLayerRaw θ 1 * Real.exp (-(1 - x) / Real.sqrt ε)
        = (-ε * iteratedDeriv 2 (twoLayerRaw θ) x + twoLayerRaw θ x -
            (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / Real.sqrt ε) -
              twoLayerRaw θ 1 * Real.exp (-(1 - x) / Real.sqrt ε)) -
            (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / Real.sqrt ε) -
              twoLayerRaw θ 1 * Real.exp (-(1 - x) / Real.sqrt ε)) - f x) -
          (-ε * -(1 / 2 : ℝ) * iteratedDeriv 2 (twoLayerRaw θ) x - twoLayerRaw θ x - f x) := by
          ring
      _ = 0 := sub_eq_zero.mpr heq
  have hraw_eq : twoLayerRaw θ = Real.sigmoid := funext twoLayerRaw_unit_single
  rw [hraw_eq] at hdiff
  have hs0 : 0 < Real.sigmoid 0 := Real.sigmoid_pos 0
  have hs1 : 0 < Real.sigmoid 1 := Real.sigmoid_pos 1
  have hd2_neg : iteratedDeriv 2 Real.sigmoid x < 0 :=
    iteratedDeriv_two_sigmoid_neg_of_pos (by norm_num [x])
  have hterm1 : 0 < -(3 / 2 : ℝ) * ε * iteratedDeriv 2 Real.sigmoid x :=
    mul_pos_of_neg_of_neg (by linarith) hd2_neg
  have hterm2 : 0 < 2 * Real.sigmoid 0 * Real.exp (-x / Real.sqrt ε) := by positivity
  have hterm3 : 0 < 2 * Real.sigmoid 1 * Real.exp (-(1 - x) / Real.sqrt ε) := by positivity
  linarith

/-- **Counterexample (Spurious $(x - 1)$ Factor on the True Reaction-Diffusion Residual)**:
for $\varepsilon = 10^{-4} > 0$, $f \equiv 1$, $\theta = (1, 1, 0) : \mathrm{TwoLayerParams}\;1$,
and $x = 1/4 \in (0, 1)$, the true interior residual
$\mathrm{reacDiffOp}\;\varepsilon\;(\mathrm{enrichedReacDiffPINN}\;\varepsilon\;\theta)\;(1/4) - 1$
equals neither $-\varepsilon(x - 1)\hat{u}_{xx}(x;\theta) + \hat{u}(x;\theta) - 1$ nor
$-\varepsilon(x - 1)\hat{u}_{xx}(x;\theta) - \hat{u}(x;\theta) - 1$. -/
theorem not_reacDiff_paper_loss_formula_extra_factor :
    let ε : ℝ := (10 : ℝ)⁻¹ ^ 4
    let θ : TwoLayerParams 1 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩
    let x : ℝ := 1 / 4
    0 < ε ∧ x ∈ Set.Ioo (0 : ℝ) 1 ∧
      reacDiffOp ε (enrichedReacDiffPINN ε θ) x - 1 ≠
        -ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x + twoLayerRaw θ x - 1 ∧
      reacDiffOp ε (enrichedReacDiffPINN ε θ) x - 1 ≠
        -ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x - twoLayerRaw θ x - 1 := by
  let ε : ℝ := (10 : ℝ)⁻¹ ^ 4
  let θ : TwoLayerParams 1 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0⟩
  let x : ℝ := 1 / 4
  have hε : 0 < ε := by positivity
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [x]
  have hraw_eq : twoLayerRaw θ = Real.sigmoid := funext twoLayerRaw_unit_single
  have hd2_neg : iteratedDeriv 2 (twoLayerRaw θ) x < 0 := by
    rw [hraw_eq]
    exact iteratedDeriv_two_sigmoid_neg_of_pos (by norm_num [x])
  have hd2_ne : iteratedDeriv 2 (twoLayerRaw θ) x ≠ 0 := hd2_neg.ne
  change 0 < ε ∧ x ∈ Set.Ioo (0 : ℝ) 1 ∧
    reacDiffOp ε (enrichedReacDiffPINN ε θ) x - 1 ≠
      -ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x + twoLayerRaw θ x - 1 ∧
    reacDiffOp ε (enrichedReacDiffPINN ε θ) x - 1 ≠
      -ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x - twoLayerRaw θ x - 1
  refine ⟨hε, hx, ?_, ?_⟩
  · intro heq
    rw [reacDiffOp_enrichedReacDiffPINN_sub hε (fun _ ↦ 1) θ x] at heq
    have hx_sub : x - 1 = -(3 / 4 : ℝ) := by norm_num [x]
    rw [hx_sub] at heq
    have hmul : (-(7 / 4 : ℝ) * ε) * iteratedDeriv 2 (twoLayerRaw θ) x = 0 := by linarith
    have hex_ne : -(7 / 4 : ℝ) * ε ≠ 0 := by linarith
    exact hd2_ne ((mul_eq_zero.mp hmul).resolve_left hex_ne)
  · intro heq
    rw [reacDiffOp_enrichedReacDiffPINN_sub hε (fun _ ↦ 1) θ x] at heq
    have hx_sub : x - 1 = -(3 / 4 : ℝ) := by norm_num [x]
    rw [hx_sub] at heq
    have hs_pos : 0 < twoLayerRaw θ x := by
      rw [hraw_eq]
      exact Real.sigmoid_pos x
    have hlin : -(7 / 4 : ℝ) * ε * iteratedDeriv 2 (twoLayerRaw θ) x +
        2 * twoLayerRaw θ x = 0 := by linarith
    have hpos1 : 0 < -(7 / 4 : ℝ) * ε * iteratedDeriv 2 (twoLayerRaw θ) x :=
      mul_pos_of_neg_of_neg (by linarith) hd2_neg
    linarith

/-- Interior physics collocation loss $\mathcal{L}(\theta, \mathcal{T})$ of the semi-analytic
enriched reaction-diffusion PINN `enrichedReacDiffPINN ε θ` on a finite interior sample `pts`. -/
noncomputable def enrichedReacDiffLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) : ℝ :=
  NeuralNetwork.physicsLoss (reacDiffOp ε) f pts (enrichedReacDiffPINN ε θ)

/-- Definitional unfolding of `enrichedReacDiffLoss`. -/
lemma enrichedReacDiffLoss_def {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    enrichedReacDiffLoss ε f pts θ =
      NeuralNetwork.physicsLoss (reacDiffOp ε) f pts (enrichedReacDiffPINN ε θ) := rfl

/-- `enrichedReacDiffLoss` is always nonnegative. -/
theorem enrichedReacDiffLoss_nonneg {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    0 ≤ enrichedReacDiffLoss ε f pts θ :=
  NeuralNetwork.physicsLoss_nonneg (reacDiffOp ε) f pts (enrichedReacDiffPINN ε θ)

/-- On a nonempty finite collocation grid, `enrichedReacDiffLoss` vanishes if and only if the
repaired reaction-diffusion residual vanishes at every collocation point (and for $\varepsilon > 0$,
iff $-\varepsilon \hat{u}_{xx}(x_i;\theta) + \hat{u}(x_i;\theta) = f(x_i)$ for all $i$). -/
theorem enrichedReacDiffLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    enrichedReacDiffLoss ε f pts θ = 0 ↔
      ∀ i, reacDiffOp ε (enrichedReacDiffPINN ε θ) (pts i) = f (pts i) :=
  NeuralNetwork.physicsLoss_eq_zero_iff (reacDiffOp ε) f pts (enrichedReacDiffPINN ε θ)

/-- **$\varepsilon$-Uniform Residual Boundedness of `enrichedReacDiffPINN`**: for every $f$
continuous on $[0, 1]$ and every parameter bundle `θ : TwoLayerParams N₁`, there exists a constant
$M \ge 0$ independent of $\varepsilon$ such that for all $\varepsilon \in (0, 1]$ and all
$x \in [0, 1]$,
$|\mathrm{reacDiffOp}\;\varepsilon\;(\mathrm{enrichedReacDiffPINN}\;\varepsilon\;\theta)\;x - f(x)|
\le M$. -/
theorem exists_uniform_bound_reacDiff_enriched_residual {N₁ : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (θ : TwoLayerParams N₁) :
    ∃ M ≥ 0, ∀ {ε : ℝ}, ε ∈ Set.Ioc (0 : ℝ) 1 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |reacDiffOp ε (enrichedReacDiffPINN ε θ) x - f x| ≤ M := by
  have hd2_cont : Continuous (iteratedDeriv 2 (twoLayerRaw θ)) := by
    rw [funext (iteratedDeriv_two_twoLayerRaw θ)]
    fun_prop
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_cont.continuousOn
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_twoLayerRaw θ).continuous.continuousOn
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨max C₂ 0 + max C₀ 0 + max Cf 0, by positivity, fun {ε} hε x hx ↦ ?_⟩
  rw [reacDiffOp_enrichedReacDiffPINN_sub hε.1 f θ x]
  have hb2 : |iteratedDeriv 2 (twoLayerRaw θ) x| ≤ max C₂ 0 :=
    (Real.norm_eq_abs _ ▸ hC₂ x hx).trans (le_max_left _ _)
  have hb0 : |twoLayerRaw θ x| ≤ max C₀ 0 :=
    (Real.norm_eq_abs _ ▸ hC₀ x hx).trans (le_max_left _ _)
  have hbf : |f x| ≤ max Cf 0 :=
    (Real.norm_eq_abs _ ▸ hCf x hx).trans (le_max_left _ _)
  have hterm1 : |-ε * iteratedDeriv 2 (twoLayerRaw θ) x| ≤ max C₂ 0 := by
    rw [abs_mul, abs_neg, abs_of_pos hε.1]
    calc
      ε * |iteratedDeriv 2 (twoLayerRaw θ) x|
          ≤ 1 * max C₂ 0 := mul_le_mul hε.2 hb2 (abs_nonneg _) zero_le_one
      _ = max C₂ 0 := one_mul _
  have htri1 := abs_sub (-ε * iteratedDeriv 2 (twoLayerRaw θ) x + twoLayerRaw θ x) (f x)
  have htri2 := abs_add_le (-ε * iteratedDeriv 2 (twoLayerRaw θ) x) (twoLayerRaw θ x)
  linarith

/-- **$\varepsilon$-Uniform Collocation Loss Boundedness**: for any parameter bundle
$\theta : \mathrm{TwoLayerParams}\;N_1$, continuous forcing $f$ on $[0, 1]$, and collocation grid
`pts` contained in $[0, 1]$, `enrichedReacDiffLoss ε f pts θ` is uniformly bounded for all
$\varepsilon \in (0, 1]$. -/
theorem exists_uniform_bound_enrichedReacDiffLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (θ : TwoLayerParams N₁) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {pts : ι → ℝ} (hpts : ∀ i, pts i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, enrichedReacDiffLoss ε f pts θ ≤ K := by
  obtain ⟨C, _, hC⟩ := exists_uniform_bound_reacDiff_enriched_residual hf θ
  refine ⟨C ^ 2, sq_nonneg C, fun ε hε ↦ ?_⟩
  rw [enrichedReacDiffLoss_def, NeuralNetwork.physicsLoss_def]
  by_cases hcard : Fintype.card ι = 0
  · rw [hcard, Nat.cast_zero, div_zero]; exact sq_nonneg C
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [div_le_iff₀ hpos]
    calc ∑ i : ι, ‖NeuralNetwork.physicsResidual (reacDiffOp ε) f
          (enrichedReacDiffPINN ε θ) (pts i)‖ ^ 2
        ≤ ∑ _i : ι, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC hε (pts i) (hpts i)) 2
      _ = C ^ 2 * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Papers.arxiv_2208_09145
