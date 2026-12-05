/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Rigollet, Austin J. Stromme, "On
   the sample complexity of entropic optimal transport", arXiv:2206.13472 (v1),
   https://arxiv.org/abs/2206.13472. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Empirical Dual Optimization: Strong Concavity and Polyak–Łojasiewicz Inequality

Strong convexity/concavity and the Polyak–Łojasiewicz (PL) inequality on real inner product
spaces, together with the empirical entropic optimal transport dual objective $\Phi_n$, its
$L^2(\mu_n) \times L^2(\nu_n)$ gradient norm, translation invariance, strong concavity on
$\mathcal{S}_L$, the empirical dual PL inequality, and the quadratic error bound.

## Main declarations

- **General Hilbert-space strong convexity, concavity, and PL inequality**:
  `ProbabilityTheory.EntropicOT.IsStronglyConvexOn`,
  `ProbabilityTheory.EntropicOT.isStronglyConvexOn_def`,
  `ProbabilityTheory.EntropicOT.isStronglyConvexOn_iff`,
  `ProbabilityTheory.EntropicOT.IsStronglyConcaveOn`,
  `ProbabilityTheory.EntropicOT.isStronglyConcaveOn_def`,
  `ProbabilityTheory.EntropicOT.isStronglyConcaveOn_iff`,
  `ProbabilityTheory.EntropicOT.pl_ineq_of_isStronglyConvexOn`,
  `ProbabilityTheory.EntropicOT.bddBelow_image_of_isStronglyConvexOn`,
  `ProbabilityTheory.EntropicOT.pl_ineq_sInf_of_isStronglyConvexOn`,
  `ProbabilityTheory.EntropicOT.bddBelow_range_of_isStronglyConvexOn`,
  `ProbabilityTheory.EntropicOT.pl_ineq_sInf_range_of_isStronglyConvexOn`,
  `ProbabilityTheory.EntropicOT.pl_ineq_sInf_range_of_le`,
  `ProbabilityTheory.EntropicOT.not_pl_ineq_sInf_range_of_isStronglyConvexOn`,
  `ProbabilityTheory.EntropicOT.pl_ineq_of_isStronglyConcaveOn`.
- **Empirical $L^2(\mu_n) \times L^2(\nu_n)$ inner product, dual objective, and $\mathcal{S}_L$**:
  `ProbabilityTheory.EntropicOT.empPairInner`, `ProbabilityTheory.EntropicOT.empPairInner_def`,
  `ProbabilityTheory.EntropicOT.empPairNormSq`, `ProbabilityTheory.EntropicOT.empPairNormSq_def`,
  `ProbabilityTheory.EntropicOT.empDualObjMat`, `ProbabilityTheory.EntropicOT.empDualObjMat_def`,
  `ProbabilityTheory.EntropicOT.empDualGradFMat`,
  `ProbabilityTheory.EntropicOT.empDualGradFMat_def`,
  `ProbabilityTheory.EntropicOT.empDualGradGMat`,
  `ProbabilityTheory.EntropicOT.empDualGradGMat_def`,
  `ProbabilityTheory.EntropicOT.empDualGradNormSqMat`,
  `ProbabilityTheory.EntropicOT.empDualGradNormSqMat_def`,
  `ProbabilityTheory.EntropicOT.empPotBall`, `ProbabilityTheory.EntropicOT.empPotBall_def`,
  `ProbabilityTheory.EntropicOT.mem_empPotBall`.
- **Translation invariance, strong concavity, PL inequality, and error bound**:
  `ProbabilityTheory.EntropicOT.empDualObjMat_add_sub`,
  `ProbabilityTheory.EntropicOT.empDualGradFMat_add_sub`,
  `ProbabilityTheory.EntropicOT.empDualGradGMat_add_sub`,
  `ProbabilityTheory.EntropicOT.empDualGradNormSqMat_add_sub`,
  `ProbabilityTheory.EntropicOT.empDualObjMat_strongly_concave`,
  `ProbabilityTheory.EntropicOT.empDualObjMat_pl`,
  `ProbabilityTheory.EntropicOT.empDualObjMat_error_bound`,
  `ProbabilityTheory.EntropicOT.empDualObjMat_error_bound_of_grad_eq_zero`.

## Source correspondence

Corresponds to `main.tex`:
- Section 2.1 (`eqn:emp_dual_objective`, `eq:gradphin`, `eq:norm_gradphin`, Remark 1):
  `empDualObjMat`, `empDualGradFMat`, `empDualGradGMat`, `empDualGradNormSqMat`,
  `empDualObjMat_add_sub`, `empDualGradFMat_add_sub`, `empDualGradGMat_add_sub`,
  `empDualGradNormSqMat_add_sub`.
- Section 5.1 (`\mathcal{S}_L`, Lemma `\ref{lem:emp_dual_sc}`,
  Proposition `\ref{prop:emp_objective_PL}`, `eq:EB`):
  `empPotBall`, `empDualObjMat_strongly_concave`, `empDualObjMat_pl`,
  `empDualObjMat_error_bound`, `empDualObjMat_error_bound_of_grad_eq_zero`.
- Appendix B.2 (`subsec:emp_objective_PL`, Proposition `\ref{prop:sc_pl}`):
  `IsStronglyConvexOn`, `IsStronglyConcaveOn`, `pl_ineq_of_isStronglyConvexOn`,
  `pl_ineq_sInf_of_isStronglyConvexOn`, `pl_ineq_sInf_range_of_isStronglyConvexOn`,
  `pl_ineq_sInf_range_of_le`, `not_pl_ineq_sInf_range_of_isStronglyConvexOn`,
  `pl_ineq_of_isStronglyConcaveOn`.

## Formalization notes

- `prop:sc_pl` (`main.tex`, lines 1530–1551): literally claims
  that $\alpha$-strong convexity of $\rho$ on a convex subset $C \subset \mathcal{H}$ implies
  $\rho(v) - \inf_{\mathcal{H}} \rho \le \frac{1}{2\alpha} \|\nabla \rho(v)\|^2$ for all
  $v \in C$, which is false when $C \subsetneq \mathcal{H}$ and $\rho$ takes smaller values
  outside $C$ (disproved in
  `ProbabilityTheory.EntropicOT.not_pl_ineq_sInf_range_of_isStronglyConvexOn`). The sharp
  repaired statements `pl_ineq_sInf_of_isStronglyConvexOn`,
  `pl_ineq_sInf_range_of_isStronglyConvexOn`, and `pl_ineq_sInf_range_of_le` replace
  $\inf_{\mathcal{H}} \rho$ with $\inf_C \rho$ or assume $C = \mathcal{H}$ or
  $\inf_{\mathcal{H}} \rho = \inf_C \rho$. See `README.md#formalization-notes`.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace Papers.arxiv_2206_13472

/-! ### 1. General Hilbert-Space Strong Convexity, Concavity, and PL Inequality -/

section HilbertPL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A differentiable function `ρ : H → ℝ` with gradient field `grad : H → H` is `α`-strongly
convex on `C : Set H` if for all `u, v ∈ C`,
`ρ v ≥ ρ u + ⟪grad u, v - u⟫ + (α / 2) * ‖u - v‖ ^ 2`. -/
def IsStronglyConvexOn (ρ : H → ℝ) (grad : H → H) (C : Set H) (α : ℝ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ρ v ≥ ρ u + ⟪grad u, v - u⟫ + (α / 2) * ‖u - v‖ ^ 2

/-- Defining condition for `ProbabilityTheory.EntropicOT.IsStronglyConvexOn`. -/
theorem isStronglyConvexOn_def (ρ : H → ℝ) (grad : H → H) (C : Set H) (α : ℝ) :
    IsStronglyConvexOn ρ grad C α = (∀ u ∈ C, ∀ v ∈ C,
      ρ v ≥ ρ u + ⟪grad u, v - u⟫ + (α / 2) * ‖u - v‖ ^ 2) := rfl

/-- Characterization of `IsStronglyConvexOn`. -/
@[simp, grind =]
theorem isStronglyConvexOn_iff {ρ : H → ℝ} {grad : H → H} {C : Set H} {α : ℝ} :
    IsStronglyConvexOn ρ grad C α ↔ ∀ u ∈ C, ∀ v ∈ C,
      ρ v ≥ ρ u + ⟪grad u, v - u⟫ + (α / 2) * ‖u - v‖ ^ 2 := Iff.rfl

/-- A differentiable function `ρ : H → ℝ` with gradient field `grad : H → H` is `α`-strongly
concave on `C : Set H` if `-ρ` with `-grad` is `α`-strongly convex on `C`. -/
def IsStronglyConcaveOn (ρ : H → ℝ) (grad : H → H) (C : Set H) (α : ℝ) : Prop :=
  IsStronglyConvexOn (-ρ) (-grad) C α

/-- Defining condition for `ProbabilityTheory.EntropicOT.IsStronglyConcaveOn`. -/
theorem isStronglyConcaveOn_def (ρ : H → ℝ) (grad : H → H) (C : Set H) (α : ℝ) :
    IsStronglyConcaveOn ρ grad C α = IsStronglyConvexOn (-ρ) (-grad) C α := rfl

/-- Direct inequality characterization of `IsStronglyConcaveOn`. -/
@[simp, grind =]
theorem isStronglyConcaveOn_iff {ρ : H → ℝ} {grad : H → H} {C : Set H} {α : ℝ} :
    IsStronglyConcaveOn ρ grad C α ↔ ∀ u ∈ C, ∀ v ∈ C,
      ρ u - ρ v ≥ ⟪grad u, u - v⟫ + (α / 2) * ‖u - v‖ ^ 2 := by
  rw [isStronglyConcaveOn_def, isStronglyConvexOn_iff]
  constructor
  · intro h u hu v hv
    have huv := h u hu v hv
    simp only [Pi.neg_apply, inner_neg_left, ← inner_neg_right, neg_sub] at huv
    linarith
  · intro h u hu v hv
    have huv := h u hu v hv
    simp only [Pi.neg_apply, inner_neg_left, ← inner_neg_right, neg_sub]
    linarith

/-- Pointwise Polyak–Łojasiewicz inequality on a set `C` for an `α`-strongly convex function
(`α > 0`): for all `v, w ∈ C`, `ρ v - ρ w ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2`. -/
theorem pl_ineq_of_isStronglyConvexOn {ρ : H → ℝ} {grad : H → H} {C : Set H} {α : ℝ}
    (hα : 0 < α) (hρ : IsStronglyConvexOn ρ grad C α) {v w : H} (hv : v ∈ C) (hw : w ∈ C) :
    ρ v - ρ w ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2 := by
  have hvw := hρ v hv w hw
  have hsq : 0 ≤ (α / 2) * ‖(w - v) + α⁻¹ • grad v‖ ^ 2 := by positivity
  have hexp : (α / 2) * ‖(w - v) + α⁻¹ • grad v‖ ^ 2 =
      (α / 2) * ‖v - w‖ ^ 2 + ⟪grad v, w - v⟫ + (1 / (2 * α)) * ‖grad v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
      real_inner_smul_right, real_inner_comm (w - v) (grad v), norm_sub_rev v w]
    have hαne : α ≠ 0 := hα.ne'
    field_simp
  linarith

/-- An `α`-strongly convex function (`α > 0`) on a nonempty set `C` has image `ρ '' C`
bounded below. -/
theorem bddBelow_image_of_isStronglyConvexOn {ρ : H → ℝ} {grad : H → H} {C : Set H}
    {α : ℝ} (hα : 0 < α) (hρ : IsStronglyConvexOn ρ grad C α) (hC : C.Nonempty) :
    BddBelow (ρ '' C) := by
  obtain ⟨v, hv⟩ := hC
  refine ⟨ρ v - (1 / (2 * α)) * ‖grad v‖ ^ 2, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  have h := pl_ineq_of_isStronglyConvexOn hα hρ hv hw
  linarith

/-- Infimum-over-`C` Polyak–Łojasiewicz inequality for an `α`-strongly convex function
(`α > 0`): for any `v ∈ C`, `ρ v - sInf (ρ '' C) ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2`. -/
theorem pl_ineq_sInf_of_isStronglyConvexOn {ρ : H → ℝ} {grad : H → H} {C : Set H} {α : ℝ}
    (hα : 0 < α) (hρ : IsStronglyConvexOn ρ grad C α) {v : H} (hv : v ∈ C) :
    ρ v - sInf (ρ '' C) ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2 := by
  have hle : ρ v - (1 / (2 * α)) * ‖grad v‖ ^ 2 ≤ sInf (ρ '' C) := by
    refine le_csInf ⟨ρ v, v, hv, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    have h := pl_ineq_of_isStronglyConvexOn hα hρ hv hw
    linarith
  linarith

/-- A globally `α`-strongly convex function (`α > 0`, `C = Set.univ`) is bounded below on a
nonempty inner product space. -/
theorem bddBelow_range_of_isStronglyConvexOn [Nonempty H] {ρ : H → ℝ} {grad : H → H}
    {α : ℝ} (hα : 0 < α) (hρ : IsStronglyConvexOn ρ grad Set.univ α) :
    BddBelow (Set.range ρ) := by
  rw [← Set.image_univ]
  exact bddBelow_image_of_isStronglyConvexOn hα hρ Set.univ_nonempty

/-- Global Polyak–Łojasiewicz inequality for a function `α`-strongly convex on `Set.univ`
(`α > 0`): for any `v : H`, `ρ v - sInf (Set.range ρ) ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2`. -/
theorem pl_ineq_sInf_range_of_isStronglyConvexOn {ρ : H → ℝ} {grad : H → H}
    {α : ℝ} (hα : 0 < α) (hρ : IsStronglyConvexOn ρ grad Set.univ α) (v : H) :
    ρ v - sInf (Set.range ρ) ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2 := by
  rw [← Set.image_univ]
  exact pl_ineq_sInf_of_isStronglyConvexOn hα hρ (Set.mem_univ v)

/-- Global-infimum Polyak–Łojasiewicz inequality on `C` when `sInf (Set.range ρ)` equals
`sInf (ρ '' C)` and `Set.range ρ` is bounded below. -/
theorem pl_ineq_sInf_range_of_le {ρ : H → ℝ} {grad : H → H} {C : Set H} {α : ℝ}
    (hα : 0 < α) (hρ : IsStronglyConvexOn ρ grad C α) (hbdd : BddBelow (Set.range ρ))
    (hsame : sInf (Set.range ρ) = sInf (ρ '' C)) {v : H} (hv : v ∈ C) :
    ρ v - sInf (Set.range ρ) ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2 := by
  have hle_img : sInf (Set.range ρ) ≤ sInf (ρ '' C) :=
    csInf_le_csInf hbdd ⟨ρ v, v, hv, rfl⟩ (Set.image_subset_range ρ C)
  have hge_img : sInf (ρ '' C) ≤ sInf (Set.range ρ) := hsame.symm.le
  rw [le_antisymm hle_img hge_img]
  exact pl_ineq_sInf_of_isStronglyConvexOn hα hρ hv

/-- Counterexample disproving the literal `prop:sc_pl` claim when $C \subsetneq \mathcal{H}$:
strong convexity of a differentiable function $\rho$ on a nonempty convex subset
$C \subset \mathbb{R}$ does not imply
$\rho(v) - \inf_{\mathbb{R}} \rho \le \frac{1}{2\alpha} \|\nabla \rho(v)\|^2$ for all
$v \in C$, witnessed by $\rho(x) = x^4 - 6x^3 + 8x^2$ on $C = [0, 1/4]$ with $\alpha = 7$ at
$v = 0$. -/
theorem not_pl_ineq_sInf_range_of_isStronglyConvexOn :
    ¬ (∀ (ρ grad : ℝ → ℝ) (C : Set ℝ) (α : ℝ), 0 < α → Convex ℝ C → C.Nonempty →
      (∀ x, HasDerivAt ρ (grad x) x) → IsStronglyConvexOn ρ grad C α →
      BddBelow (Set.range ρ) →
      ∀ v ∈ C, ρ v - sInf (Set.range ρ) ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2) := by
  intro h
  let ρ : ℝ → ℝ := fun x ↦ x ^ 4 - 6 * x ^ 3 + 8 * x ^ 2
  let grad : ℝ → ℝ := fun x ↦ 4 * x ^ 3 - 18 * x ^ 2 + 16 * x
  let C : Set ℝ := Set.Icc (0 : ℝ) (1 / 4)
  have hα : (0 : ℝ) < 7 := by norm_num
  have hconv : Convex ℝ C := convex_Icc 0 (1 / 4)
  have hne : C.Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  have hderiv : ∀ x, HasDerivAt ρ (grad x) x := fun x ↦ by
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
      simpa using hasDerivAt_pow 4 x
    have h3 : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 3) (6 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul 6
    have h2 : HasDerivAt (fun t : ℝ ↦ 8 * t ^ 2) (8 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul 8
    convert (h4.sub h3).add h2 using 1
    simp only [grad]
    ring
  have hsc : IsStronglyConvexOn ρ grad C 7 := by
    intro u hu v hv
    simp only [C, Set.mem_Icc] at hu hv
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    have hdiff : ρ v - (ρ u + (v - u) * grad u + (7 / 2 : ℝ) * (u - v) ^ 2) =
        (v - u) ^ 2 * (v ^ 2 + 2 * u * v + 3 * u ^ 2 - 6 * v - 12 * u + 9 / 2) := by
      simp only [ρ, grad]
      ring
    have hquad : 0 ≤ v ^ 2 + 2 * u * v + 3 * u ^ 2 - 6 * v - 12 * u + 9 / 2 := by
      nlinarith [hu.1, hu.2, hv.1, hv.2]
    have hmul : 0 ≤ (v - u) ^ 2 * (v ^ 2 + 2 * u * v + 3 * u ^ 2 - 6 * v - 12 * u + 9 / 2) :=
      mul_nonneg (sq_nonneg _) hquad
    linarith
  have hbdd : BddBelow (Set.range ρ) := by
    refine ⟨-10, ?_⟩
    rintro _ ⟨x, rfl⟩
    have hid : ρ x = (x ^ 2 - 3 * x - 1) ^ 2 + (x - 3) ^ 2 - 10 := by
      simp only [ρ]
      ring
    linarith [sq_nonneg (x ^ 2 - 3 * x - 1), sq_nonneg (x - 3)]
  have h0 : (0 : ℝ) ∈ C := ⟨le_rfl, by norm_num⟩
  have hpl := h ρ grad C 7 hα hconv hne hderiv hsc hbdd 0 h0
  have hinf : sInf (Set.range ρ) ≤ -9 := by
    have h3 : ρ 3 = -9 := by norm_num [ρ]
    rw [← h3]
    exact csInf_le hbdd ⟨3, rfl⟩
  have hr0 : ρ 0 = 0 := by norm_num [ρ]
  have hg0 : grad 0 = 0 := by norm_num [grad]
  rw [hr0, hg0] at hpl
  norm_num at hpl
  linarith

/-- Pointwise Polyak–Łojasiewicz inequality on a set `C` for an `α`-strongly concave function
(`α > 0`): for all `v, w ∈ C`, `ρ w - ρ v ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2`. -/
theorem pl_ineq_of_isStronglyConcaveOn {ρ : H → ℝ} {grad : H → H} {C : Set H} {α : ℝ}
    (hα : 0 < α) (hρ : IsStronglyConcaveOn ρ grad C α) {v w : H}
    (hv : v ∈ C) (hw : w ∈ C) :
    ρ w - ρ v ≤ (1 / (2 * α)) * ‖grad v‖ ^ 2 := by
  have h := pl_ineq_of_isStronglyConvexOn hα hρ hv hw
  simpa only [Pi.neg_apply, norm_neg, sub_neg_eq_add, neg_add_eq_sub] using h

end HilbertPL

/-! ### 2. Empirical $L^2(\mu_n) \times L^2(\nu_n)$ Inner Product and Dual Objective -/

section EmpiricalDual

/-- The $L^2(\mu_n) \times L^2(\nu_n)$ inner product on pairs `(u₁, v₁)` and `(u₂, v₂)`:
`(n : ℝ)⁻¹ * ∑ i, u₁ i * u₂ i + (n : ℝ)⁻¹ * ∑ j, v₁ j * v₂ j`. -/
noncomputable def empPairInner {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, u₁ i * u₂ i + (n : ℝ)⁻¹ * ∑ j, v₁ j * v₂ j

/-- Defining equation for `ProbabilityTheory.EntropicOT.empPairInner`. -/
theorem empPairInner_def {n : ℕ} (u₁ v₁ u₂ v₂ : Fin n → ℝ) :
    empPairInner u₁ v₁ u₂ v₂ =
      (n : ℝ)⁻¹ * ∑ i, u₁ i * u₂ i + (n : ℝ)⁻¹ * ∑ j, v₁ j * v₂ j := rfl

/-- The squared $L^2(\mu_n) \times L^2(\nu_n)$ norm on pairs `(u, v)`. -/
noncomputable def empPairNormSq {n : ℕ} (u v : Fin n → ℝ) : ℝ :=
  empPairInner u v u v

/-- Defining equation for `ProbabilityTheory.EntropicOT.empPairNormSq`. -/
theorem empPairNormSq_def {n : ℕ} (u v : Fin n → ℝ) :
    empPairNormSq u v = empPairInner u v u v := rfl

/-- Nonnegativity of `empPairNormSq`. -/
theorem empPairNormSq_nonneg {n : ℕ} (u v : Fin n → ℝ) : 0 ≤ empPairNormSq u v := by
  rw [empPairNormSq_def, empPairInner_def]
  refine add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) ?_)
  · exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  · exact Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j)

/-- For `n > 0`, `empPairNormSq u v = 0` iff every coordinate of `u` and `v` vanishes. -/
theorem empPairNormSq_eq_zero_iff {n : ℕ} (hn : 0 < n) (u v : Fin n → ℝ) :
    empPairNormSq u v = 0 ↔ (∀ i, u i = 0) ∧ (∀ j, v j = 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  rw [empPairNormSq_def, empPairInner_def]
  have hu : 0 ≤ (n : ℝ)⁻¹ * ∑ i, u i * u i :=
    mul_nonneg hn_pos.le (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i))
  have hv : 0 ≤ (n : ℝ)⁻¹ * ∑ j, v j * v j :=
    mul_nonneg hn_pos.le (Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (v j))
  constructor
  · intro h
    have h1 : (n : ℝ)⁻¹ * ∑ i, u i * u i = 0 := by linarith
    have h2 : (n : ℝ)⁻¹ * ∑ j, v j * v j = 0 := by linarith
    have hs1 : ∑ i, u i * u i = 0 := (mul_eq_zero.mp h1).resolve_left hn_pos.ne'
    have hs2 : ∑ j, v j * v j = 0 := (mul_eq_zero.mp h2).resolve_left hn_pos.ne'
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (u i))] at hs1
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (v j))] at hs2
    exact ⟨fun i ↦ mul_self_eq_zero.mp (hs1 i (Finset.mem_univ i)),
      fun j ↦ mul_self_eq_zero.mp (hs2 j (Finset.mem_univ j))⟩
  · rintro ⟨hu0, hv0⟩
    simp [hu0, hv0]

/-- If `empPairNormSq u₁ v₁ = 0` for `n > 0`, then `empPairInner u₁ v₁ u₂ v₂ = 0`. -/
theorem empPairInner_eq_zero_of_normSq_eq_zero {n : ℕ} (hn : 0 < n)
    {u₁ v₁ : Fin n → ℝ} (h0 : empPairNormSq u₁ v₁ = 0) (u₂ v₂ : Fin n → ℝ) :
    empPairInner u₁ v₁ u₂ v₂ = 0 := by
  obtain ⟨hu, hv⟩ := (empPairNormSq_eq_zero_iff hn u₁ v₁).mp h0
  simp [empPairInner_def, hu, hv]

/-- Matrix-parameterized empirical entropic OT dual objective $\Phi_n(f, g)$ for cost matrix
`C : Fin n → Fin n → ℝ` and regularization parameter `η : ℝ`. -/
noncomputable def empDualObjMat {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, f i + (n : ℝ)⁻¹ * ∑ j, g j -
    η⁻¹ * ((n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, Real.exp (-η * C i j + η * f i + η * g j) - 1)

/-- Defining equation for `ProbabilityTheory.EntropicOT.empDualObjMat`. -/
theorem empDualObjMat_def {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ) (f g : Fin n → ℝ) :
    empDualObjMat η C f g = (n : ℝ)⁻¹ * ∑ i, f i + (n : ℝ)⁻¹ * ∑ j, g j - η⁻¹ *
      ((n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, Real.exp (-η * C i j + η * f i + η * g j) - 1) := rfl

/-- First component of the empirical dual gradient $\nabla_f \Phi_n(f, g)$ at index `i`. -/
noncomputable def empDualGradFMat {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (i : Fin n) : ℝ :=
  1 - (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * C i j + η * f i + η * g j)

/-- Defining equation for `ProbabilityTheory.EntropicOT.empDualGradFMat`. -/
theorem empDualGradFMat_def {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (i : Fin n) :
    empDualGradFMat η C f g i =
      1 - (n : ℝ)⁻¹ * ∑ j, Real.exp (-η * C i j + η * f i + η * g j) := rfl

/-- Second component of the empirical dual gradient $\nabla_g \Phi_n(f, g)$ at index `j`. -/
noncomputable def empDualGradGMat {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (j : Fin n) : ℝ :=
  1 - (n : ℝ)⁻¹ * ∑ i, Real.exp (-η * C i j + η * f i + η * g j)

/-- Defining equation for `ProbabilityTheory.EntropicOT.empDualGradGMat`. -/
theorem empDualGradGMat_def {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (j : Fin n) :
    empDualGradGMat η C f g j =
      1 - (n : ℝ)⁻¹ * ∑ i, Real.exp (-η * C i j + η * f i + η * g j) := rfl

/-- Squared $L^2(\mu_n) \times L^2(\nu_n)$ norm $\|\nabla \Phi_n(f, g)\|_n^2$ of the empirical
dual gradient. -/
noncomputable def empDualGradNormSqMat {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) : ℝ :=
  empPairNormSq (empDualGradFMat η C f g) (empDualGradGMat η C f g)

/-- Defining equation for `ProbabilityTheory.EntropicOT.empDualGradNormSqMat`. -/
theorem empDualGradNormSqMat_def {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) :
    empDualGradNormSqMat η C f g =
      empPairNormSq (empDualGradFMat η C f g) (empDualGradGMat η C f g) := rfl

/-- Translation invariance of $\Phi_n$: shifting `(f, g)` to `(f + c, g - c)` preserves
`empDualObjMat`. -/
theorem empDualObjMat_add_sub {n : ℕ} (hn : 0 < n) (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (c : ℝ) :
    empDualObjMat η C (fun i ↦ f i + c) (fun j ↦ g j - c) = empDualObjMat η C f g := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [empDualObjMat_def, empDualObjMat_def]
  have hsum1 : ∑ i : Fin n, (f i + c) = (∑ i : Fin n, f i) + (n : ℝ) * c := by
    simp [Finset.sum_add_distrib, Finset.card_univ, Fintype.card_fin]
  have hsum2 : ∑ j : Fin n, (g j - c) = (∑ j : Fin n, g j) - (n : ℝ) * c := by
    simp [Finset.sum_sub_distrib, Finset.card_univ, Fintype.card_fin]
  have hexp : ∀ i j : Fin n,
      -η * C i j + η * (f i + c) + η * (g j - c) = -η * C i j + η * f i + η * g j :=
    fun i j ↦ by ring
  simp_rw [hexp]
  rw [hsum1, hsum2]
  field_simp
  ring

/-- Translation invariance of $\nabla_f \Phi_n$ under `(f, g) ↦ (f + c, g - c)`. -/
@[simp]
theorem empDualGradFMat_add_sub {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    empDualGradFMat η C (fun i ↦ f i + c) (fun j ↦ g j - c) i =
      empDualGradFMat η C f g i := by
  rw [empDualGradFMat_def, empDualGradFMat_def]
  have hexp : ∀ j : Fin n,
      -η * C i j + η * (f i + c) + η * (g j - c) = -η * C i j + η * f i + η * g j :=
    fun j ↦ by ring
  simp_rw [hexp]

/-- Translation invariance of $\nabla_g \Phi_n$ under `(f, g) ↦ (f + c, g - c)`. -/
@[simp]
theorem empDualGradGMat_add_sub {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (c : ℝ) (j : Fin n) :
    empDualGradGMat η C (fun i ↦ f i + c) (fun j ↦ g j - c) j =
      empDualGradGMat η C f g j := by
  rw [empDualGradGMat_def, empDualGradGMat_def]
  have hexp : ∀ i : Fin n,
      -η * C i j + η * (f i + c) + η * (g j - c) = -η * C i j + η * f i + η * g j :=
    fun i ↦ by ring
  simp_rw [hexp]

/-- Translation invariance of $\|\nabla \Phi_n(f, g)\|_n^2$ under `(f, g) ↦ (f + c, g - c)`. -/
@[simp]
theorem empDualGradNormSqMat_add_sub {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g : Fin n → ℝ) (c : ℝ) :
    empDualGradNormSqMat η C (fun i ↦ f i + c) (fun j ↦ g j - c) =
      empDualGradNormSqMat η C f g := by
  rw [empDualGradNormSqMat_def, empDualGradNormSqMat_def]
  have hf : empDualGradFMat η C (fun i ↦ f i + c) (fun j ↦ g j - c) =
      empDualGradFMat η C f g := funext (empDualGradFMat_add_sub η C f g c)
  have hg : empDualGradGMat η C (fun i ↦ f i + c) (fun j ↦ g j - c) =
      empDualGradGMat η C f g := funext (empDualGradGMat_add_sub η C f g c)
  rw [hf, hg]

/-- The bounded zero-mean potential set $\mathcal{S}_L$: pairs `(f, g)` with
`|f i| ≤ L`, `|g j| ≤ L`, and `∑ j, g j = 0`. -/
def empPotBall (n : ℕ) (L : ℝ) : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | (∀ i, |p.1 i| ≤ L) ∧ (∀ j, |p.2 j| ≤ L) ∧ ∑ j, p.2 j = 0}

/-- Defining equation for `ProbabilityTheory.EntropicOT.empPotBall`. -/
theorem empPotBall_def (n : ℕ) (L : ℝ) :
    empPotBall n L =
      {p | (∀ i, |p.1 i| ≤ L) ∧ (∀ j, |p.2 j| ≤ L) ∧ ∑ j, p.2 j = 0} := rfl

/-- Membership characterization for `ProbabilityTheory.EntropicOT.empPotBall`. -/
@[simp, grind =]
theorem mem_empPotBall {n : ℕ} {L : ℝ} {p : (Fin n → ℝ) × (Fin n → ℝ)} :
    p ∈ empPotBall n L ↔
      (∀ i, |p.1 i| ≤ L) ∧ (∀ j, |p.2 j| ≤ L) ∧ ∑ j, p.2 j = 0 := Iff.rfl

end EmpiricalDual

/-! ### 3. Strong Concavity, PL Inequality, and Error Bound for the Empirical Dual -/

section StrongConcavityAndPL

private lemma hasDerivAt_affine (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + s * b) b t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * b) (1 * b) t := (hasDerivAt_id t).mul_const b
  simpa using h1.const_add a

private lemma hasDerivAt_empExpArg (η c a₁ b₁ a₂ b₂ t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -η * c + η * (a₁ + s * b₁) + η * (a₂ + s * b₂))
      (η * (b₁ + b₂)) t := by
  have h1 := (hasDerivAt_affine a₁ b₁ t).const_mul η
  have h2 := (hasDerivAt_affine a₂ b₂ t).const_mul η
  convert ((h1.const_add (-η * c)).add h2) using 1
  ring

private lemma hasDerivAt_empLinearSum {n : ℕ} (a b : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (n : ℝ)⁻¹ * ∑ i, (a i + s * b i))
      ((n : ℝ)⁻¹ * ∑ i, b i) t := by
  have hs : HasDerivAt (fun s : ℝ ↦ ∑ i, (a i + s * b i)) (∑ i, b i) t := by
    simpa using HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_affine (a i) (b i) t
  exact hs.const_mul (n : ℝ)⁻¹

private lemma hasDerivAt_doubleSum {n : ℕ} (F : Fin n → Fin n → ℝ → ℝ)
    (F' : Fin n → Fin n → ℝ) (t : ℝ)
    (hF : ∀ i j : Fin n, HasDerivAt (F i j) (F' i j) t) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, F i j s)
      (∑ i : Fin n, ∑ j : Fin n, F' i j) t := by
  simpa using HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ hF i j

private lemma emp_line_first_deriv {n : ℕ} (η : ℝ) (hη : 0 < η) (C : Fin n → Fin n → ℝ)
    (f g f' g' : Fin n → ℝ) (t : ℝ) :
    let u : Fin n → ℝ := f' - f
    let v : Fin n → ℝ := g' - g
    let h : ℝ → ℝ := fun s ↦ empDualObjMat η C (f + s • u) (g + s • v)
    let h' : ℝ → ℝ := fun s ↦ (n : ℝ)⁻¹ * ∑ i, u i + (n : ℝ)⁻¹ * ∑ j, v j -
      (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) *
        Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j))
    HasDerivAt h (h' t) t := by
  intro u v h h'
  have hη_ne : η ≠ 0 := hη.ne'
  have hd_f := hasDerivAt_empLinearSum f u t
  have hd_g := hasDerivAt_empLinearSum g v t
  have hd_dbl := hasDerivAt_doubleSum
    (fun i j s ↦ Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j)))
    (fun i j ↦ (η * (u i + v j)) *
      Real.exp (-η * C i j + η * (f i + t * u i) + η * (g j + t * v j)))
    t fun i j ↦ by
      simpa [mul_comm] using (hasDerivAt_empExpArg η (C i j) (f i) (u i) (g j) (v j) t).exp
  have hd_sum : HasDerivAt
      (fun s ↦ η⁻¹ * ((n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j,
        Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j)) - 1))
      ((n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) *
        Real.exp (-η * C i j + η * (f i + t * u i) + η * (g j + t * v j))) t := by
    have hd_scaled := ((hd_dbl.const_mul ((n : ℝ)⁻¹ ^ 2)).sub_const 1).const_mul η⁻¹
    convert hd_scaled using 1
    simp_rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  have htot := (hd_f.add hd_g).sub hd_sum
  have hfn : ((fun s ↦ (n : ℝ)⁻¹ * ∑ i, (f i + s * u i)) +
      (fun s ↦ (n : ℝ)⁻¹ * ∑ j, (g j + s * v j)) - (fun s ↦ η⁻¹ *
        ((n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, Real.exp
          (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j)) - 1))) = h := by
    ext s; simp [h, empDualObjMat_def]
  rwa [hfn] at htot

private lemma emp_line_second_deriv {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g f' g' : Fin n → ℝ) (t : ℝ) :
    let u : Fin n → ℝ := f' - f
    let v : Fin n → ℝ := g' - g
    let h' : ℝ → ℝ := fun s ↦ (n : ℝ)⁻¹ * ∑ i, u i + (n : ℝ)⁻¹ * ∑ j, v j -
      (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) *
        Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j))
    let h'' : ℝ → ℝ := fun s ↦ -η * (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) ^ 2 *
      Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j))
    HasDerivAt h' (h'' t) t := by
  intro u v h' h''
  have hd_dbl := hasDerivAt_doubleSum
    (fun i j s ↦ (u i + v j) *
      Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j)))
    (fun i j ↦ η * (u i + v j) ^ 2 *
      Real.exp (-η * C i j + η * (f i + t * u i) + η * (g j + t * v j)))
    t fun i j ↦ by
      have hexp := (hasDerivAt_empExpArg η (C i j) (f i) (u i) (g j) (v j) t).exp.const_mul
        (u i + v j)
      convert hexp using 1
      ring
  have hd_tot := (hasDerivAt_const t ((n : ℝ)⁻¹ * ∑ i, u i +
    (n : ℝ)⁻¹ * ∑ j, v j)).sub (hd_dbl.const_mul ((n : ℝ)⁻¹ ^ 2))
  have hfn : ((fun _ : ℝ ↦ (n : ℝ)⁻¹ * ∑ i, u i + (n : ℝ)⁻¹ * ∑ j, v j) -
      (fun s ↦ (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) *
        Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j)))) = h' := rfl
  have hval : (0 : ℝ) - (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, η * (u i + v j) ^ 2 *
      Real.exp (-η * C i j + η * (f i + t * u i) + η * (g j + t * v j)) = h'' t := by
    simp only [zero_sub, h'']
    have hsum : (∑ i : Fin n, ∑ j : Fin n, η * (u i + v j) ^ 2 *
          Real.exp (-η * C i j + η * (f i + t * u i) + η * (g j + t * v j))) =
        η * ∑ i : Fin n, ∑ j : Fin n, (u i + v j) ^ 2 *
          Real.exp (-η * C i j + η * (f i + t * u i) + η * (g j + t * v j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hsum]; ring
  rwa [hfn, hval] at hd_tot

private lemma emp_sum_sq_cross_zero {n : ℕ} (hn : 0 < n) (u v : Fin n → ℝ)
    (hv : ∑ j, v j = 0) :
    (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) ^ 2 = empPairNormSq u v := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : ∀ i j : Fin n, (u i + v j) ^ 2 = u i * u i + 2 * (u i * v j) + v j * v j :=
    fun i j ↦ by ring
  simp_rw [h1]
  have hsum_in : ∀ i : Fin n, (∑ j : Fin n, (u i * u i + 2 * (u i * v j) + v j * v j)) =
      (n : ℝ) * (u i * u i) + ∑ j : Fin n, v j * v j := fun i ↦ by
    have h2 : (∑ j : Fin n, 2 * (u i * v j)) = 0 := by
      have hmul : (∑ j : Fin n, 2 * (u i * v j)) = (2 * u i) * ∑ j : Fin n, v j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul, hv, mul_zero]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hsum_in, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    empPairNormSq_def, empPairInner_def]
  field_simp

private lemma emp_sum_one_sub_mul_eq {α β : Type*} [Fintype α] [Fintype β] (r : ℝ)
    (K : α → β → ℝ) (d : α → ℝ) :
    r * ∑ a : α, (1 - r * ∑ b : β, K a b) * d a =
      r * ∑ a : α, d a - r ^ 2 * ∑ a : α, ∑ b : β, d a * K a b := by
  have hterm : ∀ a : α, (1 - r * ∑ b : β, K a b) * d a =
      d a - r * ∑ b : β, d a * K a b := fun a ↦ by
    have hmul : (∑ b : β, K a b) * d a = ∑ b : β, d a * K a b := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    rw [sub_mul, one_mul, mul_assoc, hmul]
  have hsum : (∑ a : α, (1 - r * ∑ b : β, K a b) * d a) =
      (∑ a : α, d a) - r * ∑ a : α, ∑ b : β, d a * K a b := by
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsum]; ring

private lemma emp_grad_inner_sub_eq {n : ℕ} (η : ℝ) (C : Fin n → Fin n → ℝ)
    (f g f' g' : Fin n → ℝ) :
    (n : ℝ)⁻¹ * ∑ i, (f' - f) i + (n : ℝ)⁻¹ * ∑ j, (g' - g) j -
      (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, ((f' - f) i + (g' - g) j) *
        Real.exp (-η * C i j + η * (f i + 0 * (f' - f) i) + η * (g j + 0 * (g' - g) j)) =
    -empPairInner (empDualGradFMat η C f g) (empDualGradGMat η C f g) (f - f') (g - g') := by
  rw [empPairInner_def]
  simp_rw [empDualGradFMat_def, empDualGradGMat_def, Pi.sub_apply]
  have hsplit_i := emp_sum_one_sub_mul_eq (n : ℝ)⁻¹
    (fun i j : Fin n ↦ Real.exp (-η * C i j + η * f i + η * g j)) (fun i ↦ f i - f' i)
  have hsplit_j := emp_sum_one_sub_mul_eq (n : ℝ)⁻¹
    (fun j i : Fin n ↦ Real.exp (-η * C i j + η * f i + η * g j)) (fun j ↦ g j - g' j)
  rw [Finset.sum_comm] at hsplit_j
  have hsub_f : (∑ i : Fin n, (f' i - f i)) = -∑ i : Fin n, (f i - f' i) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsub_g : (∑ j : Fin n, (g' j - g j)) = -∑ j : Fin n, (g j - g' j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsub_fg : (∑ i : Fin n, ∑ j : Fin n, (f' i - f i + (g' j - g j)) *
        Real.exp (-η * C i j + η * (f i + 0 * (f' i - f i)) + η * (g j + 0 * (g' j - g j)))) =
      -(∑ i : Fin n, ∑ j : Fin n, (f i - f' i) * Real.exp (-η * C i j + η * f i + η * g j) +
        ∑ i : Fin n, ∑ j : Fin n, (g j - g' j) *
          Real.exp (-η * C i j + η * f i + η * g j)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have hexp0 :
          -η * C i j + η * (f i + 0 * (f' i - f i)) + η * (g j + 0 * (g' j - g j)) =
            -η * C i j + η * f i + η * g j := by ring
      rw [hexp0]; ring
  rw [hsplit_i, hsplit_j, hsub_f, hsub_g, hsub_fg]
  ring

/-- Lemma 3 (`lem:emp_dual_sc`): for `0 < n`, `0 < η`, `0 < L`, cost matrix `0 ≤ C i j ≤ 1`,
and `(f, g), (f', g') ∈ empPotBall n L`, `empDualObjMat η C` is `δ`-strongly concave with
`δ = η * Real.exp (-η * (2 * L + 1))`. -/
theorem empDualObjMat_strongly_concave {n : ℕ} (hn : 0 < n) {η L : ℝ} (hη : 0 < η)
    (hL : 0 < L) {C : Fin n → Fin n → ℝ} (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    {f g f' g' : Fin n → ℝ} (hfg : (f, g) ∈ empPotBall n L)
    (hfg' : (f', g') ∈ empPotBall n L) :
    empDualObjMat η C f g - empDualObjMat η C f' g' ≥
      empPairInner (empDualGradFMat η C f g) (empDualGradGMat η C f g) (f - f') (g - g') +
        (η * Real.exp (-η * (2 * L + 1)) / 2) * empPairNormSq (f - f') (g - g') := by
  have hL_nonneg : 0 ≤ L := hL.le
  set u : Fin n → ℝ := f' - f
  set v : Fin n → ℝ := g' - g
  set δ : ℝ := η * Real.exp (-η * (2 * L + 1))
  set N : ℝ := empPairNormSq (f - f') (g - g')
  let h : ℝ → ℝ := fun s ↦ empDualObjMat η C (f + s • u) (g + s • v)
  let h' : ℝ → ℝ := fun s ↦ (n : ℝ)⁻¹ * ∑ i, u i + (n : ℝ)⁻¹ * ∑ j, v j -
    (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) *
      Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j))
  let h'' : ℝ → ℝ := fun s ↦ -η * (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) ^ 2 *
    Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j))
  have hh1 : ∀ s, HasDerivAt h (h' s) s := emp_line_first_deriv η hη C f g f' g'
  have hh2 : ∀ s, HasDerivAt h' (h'' s) s := emp_line_second_deriv η C f g f' g'
  have hN_eq : (n : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, (u i + v j) ^ 2 = N := by
    have hsq : ∀ i j : Fin n, (u i + v j) ^ 2 = ((f - f') i + (g - g') j) ^ 2 :=
      fun i j ↦ by simp only [u, v, Pi.sub_apply]; ring
    simp_rw [hsq]
    exact emp_sum_sq_cross_zero hn (f - f') (g - g') (by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hfg.2.2, hfg'.2.2, sub_self])
  let ψ : ℝ → ℝ := fun s ↦ h s + (δ * N / 2) * s ^ 2
  let ψ' : ℝ → ℝ := fun s ↦ h' s + (δ * N) * s
  let ψ'' : ℝ → ℝ := fun s ↦ h'' s + δ * N
  have hψ1 : ∀ s, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have hquad : HasDerivAt (fun t : ℝ ↦ (δ * N / 2) * (t * t)) ((δ * N) * s) s := by
      have hmul : HasDerivAt (fun t : ℝ ↦ t * t) (1 * s + s * 1) s :=
        (hasDerivAt_id s).mul (hasDerivAt_id s)
      convert hmul.const_mul (δ * N / 2) using 1; ring
    have hquad' : HasDerivAt (fun t : ℝ ↦ (δ * N / 2) * t ^ 2) ((δ * N) * s) s := by
      simpa only [sq] using hquad
    exact (hh1 s).add hquad'
  have hψ2 : ∀ s, HasDerivAt ψ' (ψ'' s) s := fun s ↦
    (hh2 s).add (by simpa using (hasDerivAt_id s).const_mul (δ * N))
  have hψ''_nonpos : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), ψ'' s ≤ 0 := fun s hs ↦ by
    have hs01 : 0 ≤ s ∧ s ≤ 1 := ⟨(interior_subset hs).1, (interior_subset hs).2⟩
    have hexp_ge : ∀ i j : Fin n, Real.exp (-η * (2 * L + 1)) ≤
        Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j)) := fun i j ↦ by
      apply Real.exp_le_exp.mpr
      have hf_lo : -L ≤ f i + s * u i := by
        have h1 : -L ≤ f i := neg_le_of_abs_le (hfg.1 i)
        have h2 : -L ≤ f' i := neg_le_of_abs_le (hfg'.1 i)
        have hc : f i + s * u i = (1 - s) * f i + s * f' i := by
          simp only [u, Pi.sub_apply]; ring
        rw [hc]; nlinarith
      have hg_lo : -L ≤ g j + s * v j := by
        have h1 : -L ≤ g j := neg_le_of_abs_le (hfg.2.1 j)
        have h2 : -L ≤ g' j := neg_le_of_abs_le (hfg'.2.1 j)
        have hc : g j + s * v j = (1 - s) * g j + s * g' j := by
          simp only [v, Pi.sub_apply]; ring
        rw [hc]; nlinarith
      have hC_le := (hC i j).2
      nlinarith
    have hsum_ge : Real.exp (-η * (2 * L + 1)) * ∑ i, ∑ j, (u i + v j) ^ 2 ≤
        ∑ i, ∑ j, (u i + v j) ^ 2 *
          Real.exp (-η * C i j + η * (f i + s * u i) + η * (g j + s * v j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_comm (Real.exp (-η * (2 * L + 1)))]
      exact mul_le_mul_of_nonneg_left (hexp_ge i j) (sq_nonneg _)
    have hh''_le : h'' s ≤ -(δ * N) := by
      simp only [h'']
      have hcoeff : 0 ≤ η * (n : ℝ)⁻¹ ^ 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsum_ge hcoeff
      have hleft : η * (n : ℝ)⁻¹ ^ 2 *
          (Real.exp (-η * (2 * L + 1)) * ∑ i, ∑ j, (u i + v j) ^ 2) = δ * N := by
        rw [← hN_eq]; simp only [δ]; ring
      linarith
    simp only [ψ'']; linarith
  have hψ'_antitone : AntitoneOn ψ' (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (hψ2 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hψ2 s).hasDerivWithinAt) hψ''_nonpos
  let χ : ℝ → ℝ := fun s ↦ ψ s - h' 0 * s
  have hχ1 : ∀ s, HasDerivAt χ (ψ' s - h' 0) s := fun s ↦
    (hψ1 s).sub (by simpa using (hasDerivAt_id s).const_mul (h' 0))
  have hχ_antitone : AntitoneOn χ (Set.Icc 0 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun s _ ↦ (hχ1 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hχ1 s).hasDerivWithinAt) fun s hs ↦ by
        have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
        have hle := hψ'_antitone (Set.left_mem_Icc.mpr zero_le_one) hs01 hs01.1
        have h0 : ψ' 0 = h' 0 := by simp [ψ']
        linarith
  have hχ10 := hχ_antitone (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hh0 : h 0 = empDualObjMat η C f g := by simp [h]
  have hh1_val : h 1 = empDualObjMat η C f' g' := by
    have hf1 : f + (1 : ℝ) • u = f' := by ext i; simp [u]
    have hg1 : g + (1 : ℝ) • v = g' := by ext j; simp [v]
    simp only [h, hf1, hg1]
  have hh'0 : h' 0 = -empPairInner (empDualGradFMat η C f g) (empDualGradGMat η C f g)
      (f - f') (g - g') := by
    simpa only [h', u, v] using emp_grad_inner_sub_eq η C f g f' g'
  simp only [χ, ψ, one_pow, mul_one, mul_zero, zero_pow two_ne_zero, add_zero, sub_zero]
    at hχ10
  rw [hh0, hh1_val, hh'0] at hχ10
  linarith

private noncomputable def empToEucl (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim (fun i ↦ (Real.sqrt (n : ℝ))⁻¹ * p.1 i)
    (fun j ↦ (Real.sqrt (n : ℝ))⁻¹ * p.2 j))

private noncomputable def empFromEucl (n : ℕ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ Real.sqrt (n : ℝ) * x (Sum.inl i), fun j ↦ Real.sqrt (n : ℝ) * x (Sum.inr j))

private lemma empFromEucl_empToEucl {n : ℕ} (hn : 0 < n)
    (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    empFromEucl n (empToEucl n p) = p := by
  have hsq : Real.sqrt (n : ℝ) ≠ 0 := by positivity
  ext i <;> simp [empFromEucl, empToEucl, hsq]

private lemma empToEucl_sub {n : ℕ} (p q : (Fin n → ℝ) × (Fin n → ℝ)) :
    empToEucl n (p - q) = empToEucl n p - empToEucl n q := by
  ext k
  rcases k with i | j <;> simp [empToEucl, mul_sub]

private lemma inner_empToEucl_half {n : ℕ} (u v : Fin n → ℝ) :
    ∑ i : Fin n, ⟪(Real.sqrt (n : ℝ))⁻¹ * u i, (Real.sqrt (n : ℝ))⁻¹ * v i⟫ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, u i * v i := by
  have hs : (Real.sqrt (n : ℝ))⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  rw [← hs]
  ring

private lemma inner_empToEucl {n : ℕ} (p q : (Fin n → ℝ) × (Fin n → ℝ)) :
    ⟪empToEucl n p, empToEucl n q⟫ = empPairInner p.1 p.2 q.1 q.2 := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, empPairInner_def]
  simp only [empToEucl, Sum.elim_inl, Sum.elim_inr]
  rw [inner_empToEucl_half p.1 q.1, inner_empToEucl_half p.2 q.2]

private lemma norm_sq_empToEucl {n : ℕ} (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    ‖empToEucl n p‖ ^ 2 = empPairNormSq p.1 p.2 := by
  rw [← real_inner_self_eq_norm_sq, inner_empToEucl p p, empPairNormSq_def]

/-- Proposition 4 (`prop:emp_objective_PL`): for `0 < n`, `0 < η`, `0 < L`, cost matrix
`0 ≤ C i j ≤ 1`, and `(f_n, g_n), (f, g) ∈ empPotBall n L`,
`empDualObjMat η C f_n g_n - empDualObjMat η C f g` is at most
`(exp (η * (2 * L + 1)) / (2 * η)) * empDualGradNormSqMat η C f g`. -/
theorem empDualObjMat_pl {n : ℕ} (hn : 0 < n) {η L : ℝ} (hη : 0 < η) (hL : 0 < L)
    {C : Fin n → Fin n → ℝ} (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    {f_n g_n f g : Fin n → ℝ} (hopt : (f_n, g_n) ∈ empPotBall n L)
    (hfg : (f, g) ∈ empPotBall n L) :
    empDualObjMat η C f_n g_n - empDualObjMat η C f g ≤
      (Real.exp (η * (2 * L + 1)) / (2 * η)) * empDualGradNormSqMat η C f g := by
  let ρ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ := fun x ↦
    empDualObjMat η C (empFromEucl n x).1 (empFromEucl n x).2
  let grad : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
    fun x ↦
      let p := empFromEucl n x
      empToEucl n (empDualGradFMat η C p.1 p.2, empDualGradGMat η C p.1 p.2)
  let S : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n)) := empToEucl n '' empPotBall n L
  let α : ℝ := η * Real.exp (-η * (2 * L + 1))
  have hα : 0 < α := mul_pos hη (Real.exp_pos _)
  have hsc : IsStronglyConcaveOn ρ grad S α := by
    rw [isStronglyConcaveOn_iff]
    rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩
    have h1 := empDualObjMat_strongly_concave hn hη hL hC hp hq
    simp only [ρ, grad, empFromEucl_empToEucl hn p, empFromEucl_empToEucl hn q]
    rw [← empToEucl_sub, inner_empToEucl, norm_sq_empToEucl]
    exact h1
  have hpl := pl_ineq_of_isStronglyConcaveOn hα hsc
    (Set.mem_image_of_mem (empToEucl n) hfg) (Set.mem_image_of_mem (empToEucl n) hopt)
  simp only [ρ, grad, empFromEucl_empToEucl hn (f, g),
    empFromEucl_empToEucl hn (f_n, g_n)] at hpl
  rw [norm_sq_empToEucl, ← empDualGradNormSqMat_def] at hpl
  have hconst : 1 / (2 * α) = Real.exp (η * (2 * L + 1)) / (2 * η) := by
    have hη_ne : η ≠ 0 := hη.ne'
    have hexp_ne : Real.exp (η * (2 * L + 1)) ≠ 0 := Real.exp_ne_zero _
    simp only [α, neg_mul, Real.exp_neg]
    field_simp
  rwa [← hconst]

/-- Quadratic error bound (`eq:EB`): if `(f_n, g_n) ∈ empPotBall n 2` satisfies
`empDualGradNormSqMat η C f_n g_n = 0` and `(f, g) ∈ empPotBall n 2`, then
`empPairNormSq (f_n - f) (g_n - g) ≤ (exp (10 * η) / η ^ 2) * empDualGradNormSqMat η C f g`. -/
theorem empDualObjMat_error_bound {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {C : Fin n → Fin n → ℝ} (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    {f_n g_n f g : Fin n → ℝ} (hopt : (f_n, g_n) ∈ empPotBall n 2)
    (hgrad : empDualGradNormSqMat η C f_n g_n = 0) (hfg : (f, g) ∈ empPotBall n 2) :
    empPairNormSq (f_n - f) (g_n - g) ≤
      (Real.exp (10 * η) / η ^ 2) * empDualGradNormSqMat η C f g := by
  have hsc := empDualObjMat_strongly_concave hn hη (by norm_num) hC hopt hfg
  rw [empPairInner_eq_zero_of_normSq_eq_zero hn hgrad (f_n - f) (g_n - g), zero_add] at hsc
  have hpl := empDualObjMat_pl hn hη (by norm_num) hC hopt hfg
  have hcomb : (η * Real.exp (-η * (2 * 2 + 1)) / 2) * empPairNormSq (f_n - f) (g_n - g) ≤
      (Real.exp (η * (2 * 2 + 1)) / (2 * η)) * empDualGradNormSqMat η C f g :=
    hsc.trans hpl
  have hcoeff : 0 < η * Real.exp (-η * (2 * 2 + 1)) / 2 := by positivity
  have hdiv := div_le_div_of_nonneg_right hcomb hcoeff.le
  rw [mul_div_cancel_left₀ _ hcoeff.ne', mul_div_right_comm] at hdiv
  have hconst : Real.exp (η * (2 * 2 + 1)) / (2 * η) /
      (η * Real.exp (-η * (2 * 2 + 1)) / 2) = Real.exp (10 * η) / η ^ 2 := by
    have heq1 : η * (2 * 2 + 1) = 5 * η := by ring
    have heq2 : -η * (2 * 2 + 1) = -(5 * η) := by ring
    have heq3 : Real.exp (10 * η) = Real.exp (5 * η) * Real.exp (5 * η) := by
      rw [← Real.exp_add]; ring_nf
    rw [heq1, heq2, Real.exp_neg, heq3]
    have hη_ne : η ≠ 0 := hη.ne'
    have hexp_ne : Real.exp (5 * η) ≠ 0 := Real.exp_ne_zero _
    field_simp
  rwa [hconst] at hdiv

/-- Variant of `empDualObjMat_error_bound` taking componentwise gradient-zero hypotheses
`∀ i, empDualGradFMat η C f_n g_n i = 0` and `∀ j, empDualGradGMat η C f_n g_n j = 0`. -/
theorem empDualObjMat_error_bound_of_grad_eq_zero {n : ℕ} (hn : 0 < n) {η : ℝ} (hη : 0 < η)
    {C : Fin n → Fin n → ℝ} (hC : ∀ i j, 0 ≤ C i j ∧ C i j ≤ 1)
    {f_n g_n f g : Fin n → ℝ} (hopt : (f_n, g_n) ∈ empPotBall n 2)
    (hgradF : ∀ i, empDualGradFMat η C f_n g_n i = 0)
    (hgradG : ∀ j, empDualGradGMat η C f_n g_n j = 0) (hfg : (f, g) ∈ empPotBall n 2) :
    empPairNormSq (f_n - f) (g_n - g) ≤
      (Real.exp (10 * η) / η ^ 2) * empDualGradNormSqMat η C f g := by
  refine empDualObjMat_error_bound hn hη hC hopt ?_ hfg
  simp [empDualGradNormSqMat_def, empPairNormSq_def, empPairInner_def, hgradF, hgradG]

end StrongConcavityAndPL

end Papers.arxiv_2206_13472
