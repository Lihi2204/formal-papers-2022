module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfei Song, "Positive Invariance Condition
   for Continuous Dynamical Systems Based on Nagumo Theorem", arXiv:2207.05429,
   https://arxiv.org/abs/2207.05429. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Papers.arxiv_2207_05429.ConvexSets

import PaperLib.Optimization.Conic.FinitelyGenerated
import PaperLib.Optimization.LinearProgramming.NormalEquations
import PaperLib.Optimization.LinearProgramming.StandardForm
import PaperLib.Optimization.LinearProgramming.StrongDuality
import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# LP and QP Optimization Models for V-Polytope Vertex Positive Invariance

This module formalizes the linear and quadratic optimization formulations from Section 3.2 of
Yunfei Song, *Positive Invariance Condition for Continuous Dynamical Systems Based on Nagumo
Theorem* (`arXiv:2207.05429v1`, lines 513–644) for verifying whether a vector $f(t_0, x^i)$ lies
in the tangent cone of a V-polytope $\mathcal{P} = \mathrm{conv}\{x^1, \dots, x^{\ell_1}\}$ at an
extreme point $x^i$:

1. **Homogeneous barycentric reformulation `(16)`**: `IsPolytopeVertexTangentCoeff` and
   `homogenizeVertexCoeff`, proving equivalence between
   $f = \sum_{j \neq i} \alpha_j^{(i)} (x^j - x^i)$ ($\alpha_j^{(i)} \ge 0$) and
   $X \alpha^{(i)} = f$, $e^\top \alpha^{(i)} = 0$, $\alpha_j^{(i)} \ge 0$ ($j \neq i$).
2. **Augmented system, LP feasibility model `(17)`, and normal equations**: `augVertexMatrix`
   $\tilde{X} = [X^\top, e]^\top$ and `augFieldVec` $\tilde{f} = (f^\top, 0)^\top$, proving
   that column injectivity of $\tilde{X}$ forces $\ell_1 \le n + 1$, positive definiteness and
   invertibility of $\tilde{X}^\top \tilde{X}$, and uniqueness of the normal-equation candidate
   $\alpha^{(i)} = (\tilde{X}^\top \tilde{X})^{-1} \tilde{X}^\top \tilde{f}$.
3. **LP dual `(18)` and primal-dual slack system `(19)`**: `IsDualFeasible18`, weak duality,
   Farkas strong duality, and equivalence between LP feasibility `(17)` and the slack system `(19)`.
4. **Quadratic optimization model `(20)`, LICQ, and KKT `(22)`–`(25)`**: `qpObj`, `qpFeasible`,
   `qpLagrangian`, `IsQPKKTPoint`, and `qpNonlinearProgram`, proving unconditional feasibility and
   attainment via Hilbert projection onto a finitely generated proper cone, zero-objective
   characterization of `(17)` feasibility, unconditional LICQ at every feasible point, and exact
   equivalence between KKT points and global minimizers, together with concrete `Fin 2` / `Fin 3`
   feasible and infeasible witnesses.

## Main declarations

- `IsPolytopeVertexTangentCoeff`, `homogenizeVertexCoeff`,
  `isPolytopeVertexTangentCoeff_iff_exists_diff_sum`.
- `augVertexMatrix`, `augFieldVec`, `augVertexMatrix_mulVec_eq_augFieldVec_iff`,
  `isPolytopeVertexTangentCoeff_iff_aug`, `card_le_add_one_of_injective_augVertexMatrix`,
  `posDef_augGram`, `isUnit_augGram`, `normalEqSol`, `eq_normalEqSol_of_aug_mulVec_eq`,
  `exists_isPolytopeVertexTangentCoeff_iff_normalEqSol`.
- `IsDualFeasible18`, `IsDualOptimal18`, `weak_duality_17_18`, `strong_duality_17_18_iff`,
  `IsPrimalDualSlack19`, `exists_isPolytopeVertexTangentCoeff_iff_exists_isPrimalDualSlack19`.
- `qpObj`, `qpFeasible`, `zero_mem_qpFeasible`, `exists_qp_minimizer`, `qpObj_eq_zero_iff`,
  `exists_qpFeasible_qpObj_eq_zero_iff`, `qp_optimal_pos_of_infeasible`, `qpLagrangian`,
  `IsQPKKTPoint`, `qpNonlinearProgram`, `qpNonlinearProgram_hasLICQ`,
  `qpNonlinearProgram_isKKTPoint_iff`, `isQPKKTPoint_iff_isGlobalMin`.
- `exists_joint_lp_qp_kkt_witness_fin2_fin3`, `exists_infeasible_qp_kkt_witness_fin2_fin3`.

## Source correspondence

- Equation `(16)` (`\label{iceq231}`, lines 518–523): `IsPolytopeVertexTangentCoeff`,
  `homogenizeVertexCoeff`, `isPolytopeVertexTangentCoeff_iff_exists_diff_sum`.
- Augmented notation and LP feasibility model `(17)` (`\label{iceq27}`, lines 525–560) and
  normal-equation solution (line 553): `augVertexMatrix`, `augFieldVec`,
  `augVertexMatrix_mulVec_eq_augFieldVec_iff`, `posDef_augGram`, `normalEqSol`,
  `eq_normalEqSol_of_aug_mulVec_eq`, `exists_isPolytopeVertexTangentCoeff_iff_normalEqSol`.
- LP dual `(18)` and primal-dual slack system `(19)` (lines 582–598): `IsDualFeasible18`,
  `weak_duality_17_18`, `strong_duality_17_18_iff`, `IsPrimalDualSlack19`,
  `exists_isPolytopeVertexTangentCoeff_iff_exists_isPrimalDualSlack19`.
- Quadratic optimization model `(20)` (`\label{iceq232}`, lines 602–642), Lagrangian `(21)`,
  LICQ, and KKT `(22)`–`(25)`: `qpObj`, `qpFeasible`, `exists_qp_minimizer`, `qpObj_eq_zero_iff`,
  `qp_optimal_pos_of_infeasible`, `qpLagrangian`, `IsQPKKTPoint`, `qpNonlinearProgram`,
  `qpNonlinearProgram_hasLICQ`, `isQPKKTPoint_iff_isGlobalMin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_05429.PolytopeOpt

noncomputable section

open Set _root_.Matrix Optimization
open scoped Matrix InnerProductSpace

/-! ### 1. Homogeneous Barycentric Reformulation `(16)` -/

section HomogeneousReformulation

variable {n ℓ₁ : ℕ}

/-- Homogeneous barycentric tangent-cone condition `(16)`:
$X \alpha^{(i)} = f$, $e^\top \alpha^{(i)} = 0$, and $\alpha_j^{(i)} \ge 0$ for $j \neq i$. -/
@[expose] def IsPolytopeVertexTangentCoeff (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (i : Fin ℓ₁) (α : Fin ℓ₁ → ℝ) : Prop :=
  X *ᵥ α = f ∧ Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧ ∀ j ≠ i, 0 ≤ α j

lemma isPolytopeVertexTangentCoeff_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (i : Fin ℓ₁) (α : Fin ℓ₁ → ℝ) :
    IsPolytopeVertexTangentCoeff X f i α =
      (X *ᵥ α = f ∧ Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧ ∀ j ≠ i, 0 ≤ α j) := rfl

@[simp, grind =] lemma isPolytopeVertexTangentCoeff_iff {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ} :
    IsPolytopeVertexTangentCoeff X f i α ↔
      X *ᵥ α = f ∧ Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧ ∀ j ≠ i, 0 ≤ α j := Iff.rfl

theorem IsPolytopeVertexTangentCoeff.mulVec_eq {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ}
    (h : IsPolytopeVertexTangentCoeff X f i α) : X *ᵥ α = f := h.1

theorem IsPolytopeVertexTangentCoeff.onesVec_dotProduct_eq {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ}
    (h : IsPolytopeVertexTangentCoeff X f i α) : Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 := h.2.1

theorem IsPolytopeVertexTangentCoeff.nonneg_of_ne {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ}
    (h : IsPolytopeVertexTangentCoeff X f i α) {j : Fin ℓ₁} (hj : j ≠ i) : 0 ≤ α j := h.2.2 j hj

/-- From $e^\top \alpha^{(i)} = 0$, the $i$-th entry equals $-\sum_{j \neq i} \alpha_j^{(i)}$. -/
theorem IsPolytopeVertexTangentCoeff.entry_self_eq_neg_sum {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ}
    (h : IsPolytopeVertexTangentCoeff X f i α) : α i = -∑ j ∈ Finset.univ.erase i, α j := by
  have hsum : ∑ j : Fin ℓ₁, α j = 0 := by simpa using h.onesVec_dotProduct_eq
  linarith [Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)]

/-- Given off-diagonal coefficients $\beta_j$ ($j \neq i$), sets the $i$-th entry to
$-\sum_{j \neq i} \beta_j$ so that the entries sum to zero. -/
@[expose] def homogenizeVertexCoeff (i : Fin ℓ₁) (β : Fin ℓ₁ → ℝ) : Fin ℓ₁ → ℝ :=
  Function.update β i (-∑ j ∈ Finset.univ.erase i, β j)

lemma homogenizeVertexCoeff_def (i : Fin ℓ₁) (β : Fin ℓ₁ → ℝ) :
    homogenizeVertexCoeff i β = Function.update β i (-∑ j ∈ Finset.univ.erase i, β j) := rfl

@[simp, grind =] lemma homogenizeVertexCoeff_self (i : Fin ℓ₁) (β : Fin ℓ₁ → ℝ) :
    homogenizeVertexCoeff i β i = -∑ j ∈ Finset.univ.erase i, β j := Function.update_self ..

@[simp, grind =] lemma homogenizeVertexCoeff_of_ne (i : Fin ℓ₁) (β : Fin ℓ₁ → ℝ)
    {j : Fin ℓ₁} (hj : j ≠ i) : homogenizeVertexCoeff i β j = β j := Function.update_of_ne hj ..

theorem onesVec_dotProduct_homogenizeVertexCoeff (i : Fin ℓ₁) (β : Fin ℓ₁ → ℝ) :
    Matrix.onesVec ℓ₁ ⬝ᵥ homogenizeVertexCoeff i β = 0 := by
  rw [homogenizeVertexCoeff_def, Matrix.onesVec_dotProduct_update, Matrix.onesVec_dotProduct]
  linarith [Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)]

theorem mulVec_homogenizeVertexCoeff (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (i : Fin ℓ₁)
    (β : Fin ℓ₁ → ℝ) :
    X *ᵥ homogenizeVertexCoeff i β =
      ∑ j ∈ Finset.univ.erase i, β j • (fun r ↦ X r j - X r i) := by
  ext r
  simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), homogenizeVertexCoeff_self]
  have herase : ∑ j ∈ Finset.univ.erase i, X r j * homogenizeVertexCoeff i β j =
      ∑ j ∈ Finset.univ.erase i, X r j * β j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [homogenizeVertexCoeff_of_ne i β (Finset.ne_of_mem_erase hj)]
  rw [herase, mul_neg, Finset.mul_sum, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem isPolytopeVertexTangentCoeff_homogenizeVertexCoeff_iff (X : Matrix (Fin n) (Fin ℓ₁) ℝ)
    (f : Fin n → ℝ) (i : Fin ℓ₁) (β : Fin ℓ₁ → ℝ) :
    IsPolytopeVertexTangentCoeff X f i (homogenizeVertexCoeff i β) ↔
      (∀ j ≠ i, 0 ≤ β j) ∧ f = ∑ j ∈ Finset.univ.erase i, β j • (fun r ↦ X r j - X r i) := by
  rw [isPolytopeVertexTangentCoeff_iff, mulVec_homogenizeVertexCoeff,
    onesVec_dotProduct_homogenizeVertexCoeff]
  refine ⟨fun ⟨hf, _, hβ⟩ ↦ ⟨fun j hj ↦ ?_, hf.symm⟩, fun ⟨hβ, hf⟩ ↦ ⟨hf.symm, rfl, fun j hj ↦ ?_⟩⟩
  · simpa [hj] using hβ j hj
  · simpa [hj] using hβ j hj

/-- Equivalence between the difference-cone condition `(15)` and the homogeneous barycentric
reformulation `(16)`. -/
theorem isPolytopeVertexTangentCoeff_iff_exists_diff_sum (X : Matrix (Fin n) (Fin ℓ₁) ℝ)
    (f : Fin n → ℝ) (i : Fin ℓ₁) :
    (∃ α, IsPolytopeVertexTangentCoeff X f i α) ↔
      ∃ β : Fin ℓ₁ → ℝ, (∀ j ≠ i, 0 ≤ β j) ∧
        f = ∑ j ∈ Finset.univ.erase i, β j • (fun r ↦ X r j - X r i) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨α, hα⟩
    have heq : homogenizeVertexCoeff i α = α := by
      ext j
      by_cases hj : j = i
      · rw [hj, homogenizeVertexCoeff_self]; exact hα.entry_self_eq_neg_sum.symm
      · exact homogenizeVertexCoeff_of_ne i α hj
    exact ⟨α,
      (isPolytopeVertexTangentCoeff_homogenizeVertexCoeff_iff X f i α).1 (heq.symm ▸ hα)⟩
  · rintro ⟨β, hβ⟩
    exact ⟨homogenizeVertexCoeff i β,
      (isPolytopeVertexTangentCoeff_homogenizeVertexCoeff_iff X f i β).2 hβ⟩

end HomogeneousReformulation

/-! ### 2. Augmented System, LP Feasibility Model `(17)`, and Normal Equations -/

section AugmentedSystem

variable {n ℓ₁ : ℕ}

/-- Augmented vertex matrix $\tilde{X} = [X^\top, e]^\top \in \mathbb{R}^{(n+1) \times \ell_1}$. -/
@[expose] def augVertexMatrix (X : Matrix (Fin n) (Fin ℓ₁) ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin ℓ₁) ℝ :=
  Matrix.of fun x j ↦ Sum.casesOn x (fun r ↦ X r j) (fun _ ↦ 1)

lemma augVertexMatrix_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) :
    augVertexMatrix X = Matrix.of fun x j ↦ Sum.casesOn x (fun r ↦ X r j) (fun _ ↦ 1) := rfl

@[simp, grind =] lemma augVertexMatrix_apply_inl (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (r : Fin n)
    (j : Fin ℓ₁) : augVertexMatrix X (Sum.inl r) j = X r j := rfl

@[simp, grind =] lemma augVertexMatrix_apply_inr (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (u : Unit)
    (j : Fin ℓ₁) : augVertexMatrix X (Sum.inr u) j = 1 := rfl

/-- Augmented vector field $\tilde{f} = (f^\top, 0)^\top \in \mathbb{R}^{n+1}$. -/
@[expose] def augFieldVec (f : Fin n → ℝ) : Fin n ⊕ Unit → ℝ := Sum.elim f (fun _ ↦ 0)

lemma augFieldVec_def (f : Fin n → ℝ) : augFieldVec f = Sum.elim f (fun _ ↦ 0) := rfl

@[simp, grind =] lemma augFieldVec_apply_inl (f : Fin n → ℝ) (r : Fin n) :
    augFieldVec f (Sum.inl r) = f r := rfl

@[simp, grind =] lemma augFieldVec_apply_inr (f : Fin n → ℝ) (u : Unit) :
    augFieldVec f (Sum.inr u) = 0 := rfl

theorem augVertexMatrix_mulVec_eq_augFieldVec_iff (X : Matrix (Fin n) (Fin ℓ₁) ℝ)
    (f : Fin n → ℝ) (α : Fin ℓ₁ → ℝ) :
    augVertexMatrix X *ᵥ α = augFieldVec f ↔ X *ᵥ α = f ∧ Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 := by
  refine ⟨fun h ↦ ⟨funext fun r ↦ ?_, ?_⟩, fun ⟨hX, he⟩ ↦ funext fun x ↦ ?_⟩
  · simpa [augVertexMatrix, augFieldVec, mulVec, dotProduct] using congrFun h (Sum.inl r)
  · simpa [augVertexMatrix, augFieldVec, mulVec, dotProduct] using congrFun h (Sum.inr ())
  · cases x with
    | inl r => simpa [augVertexMatrix, augFieldVec, mulVec, dotProduct] using congrFun hX r
    | inr u => simpa [augVertexMatrix, augFieldVec, mulVec, dotProduct] using he

/-- Feasibility of the linear feasibility model `(17)` is equivalent to
`IsPolytopeVertexTangentCoeff`. -/
theorem isPolytopeVertexTangentCoeff_iff_aug (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (i : Fin ℓ₁) (α : Fin ℓ₁ → ℝ) :
    IsPolytopeVertexTangentCoeff X f i α ↔
      augVertexMatrix X *ᵥ α = augFieldVec f ∧ ∀ j ≠ i, 0 ≤ α j := by
  rw [isPolytopeVertexTangentCoeff_iff, augVertexMatrix_mulVec_eq_augFieldVec_iff, and_assoc]

/-- Linear independence of the columns of $X$ implies linear independence of the columns of
$\tilde{X}$. -/
theorem injective_augVertexMatrix_of_injective {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    (hX : Function.Injective X.mulVec) : Function.Injective (augVertexMatrix X).mulVec := by
  intro α₁ α₂ h
  apply hX
  ext r
  simpa [augVertexMatrix, mulVec, dotProduct] using congrFun h (Sum.inl r)

/-- Column injectivity of $\tilde{X} \in \mathbb{R}^{(n+1) \times \ell_1}$ forces
$\ell_1 \le n + 1$. -/
theorem card_le_add_one_of_injective_augVertexMatrix {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    (hX : Function.Injective (augVertexMatrix X).mulVec) : ℓ₁ ≤ n + 1 := by
  have hlin : Function.Injective (augVertexMatrix X).mulVecLin := hX
  have hfin := LinearMap.finrank_le_finrank_of_injective hlin
  simpa [Module.finrank_pi, Fintype.card_sum] using hfin

/-- When $\tilde{X}$ has linearly independent columns, the Gram matrix $\tilde{X}^\top \tilde{X}$
is positive definite. -/
theorem posDef_augGram {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    (hX : Function.Injective (augVertexMatrix X).mulVec) :
    ((augVertexMatrix X)ᵀ * augVertexMatrix X).PosDef := by
  simpa using posDef_mul_transpose_of_injective (A := (augVertexMatrix X)ᵀ) (by simpa using hX)

/-- When $\tilde{X}$ has linearly independent columns, $\tilde{X}^\top \tilde{X}$ is invertible. -/
theorem isUnit_augGram {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    (hX : Function.Injective (augVertexMatrix X).mulVec) :
    IsUnit ((augVertexMatrix X)ᵀ * augVertexMatrix X) := by
  simpa using isUnit_mul_transpose_of_injective (A := (augVertexMatrix X)ᵀ) (by simpa using hX)

/-- Normal-equation candidate $(\tilde{X}^\top \tilde{X})^{-1} \tilde{X}^\top \tilde{f}$ from
line 553. -/
@[expose] def normalEqSol (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) : Fin ℓ₁ → ℝ :=
  ((augVertexMatrix X)ᵀ * augVertexMatrix X)⁻¹ *ᵥ ((augVertexMatrix X)ᵀ *ᵥ augFieldVec f)

lemma normalEqSol_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) :
    normalEqSol X f =
      ((augVertexMatrix X)ᵀ * augVertexMatrix X)⁻¹ *ᵥ ((augVertexMatrix X)ᵀ *ᵥ augFieldVec f) :=
  rfl

/-- Under column injectivity of $\tilde{X}$, any solution of $\tilde{X}\alpha = \tilde{f}$ is
unique and equals $(\tilde{X}^\top \tilde{X})^{-1}\tilde{X}^\top\tilde{f}$. -/
theorem eq_normalEqSol_of_aug_mulVec_eq {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    (hX : Function.Injective (augVertexMatrix X).mulVec) {f : Fin n → ℝ} {α : Fin ℓ₁ → ℝ}
    (hα : augVertexMatrix X *ᵥ α = augFieldVec f) : α = normalEqSol X f := by
  have hgram : ((augVertexMatrix X)ᵀ * augVertexMatrix X) *ᵥ α =
      (augVertexMatrix X)ᵀ *ᵥ augFieldVec f := by
    rw [← mulVec_mulVec, hα]
  have hdet : IsUnit ((augVertexMatrix X)ᵀ * augVertexMatrix X).det :=
    isUnit_iff_ne_zero.mpr (posDef_augGram hX).det_pos.ne'
  have hinv : ((augVertexMatrix X)ᵀ * augVertexMatrix X)⁻¹ *
      ((augVertexMatrix X)ᵀ * augVertexMatrix X) = 1 :=
    nonsing_inv_mul _ hdet
  calc
    α = (1 : Matrix (Fin ℓ₁) (Fin ℓ₁) ℝ) *ᵥ α := (one_mulVec α).symm
    _ = (((augVertexMatrix X)ᵀ * augVertexMatrix X)⁻¹ *
          ((augVertexMatrix X)ᵀ * augVertexMatrix X)) *ᵥ α := by rw [hinv]
    _ = ((augVertexMatrix X)ᵀ * augVertexMatrix X)⁻¹ *ᵥ
          (((augVertexMatrix X)ᵀ * augVertexMatrix X) *ᵥ α) := (mulVec_mulVec ..).symm
    _ = normalEqSol X f := by rw [hgram, normalEqSol_def]

/-- Under column injectivity of $\tilde{X}$, model `(17)` is feasible if and only if
`normalEqSol X f` solves $\tilde{X}\alpha = \tilde{f}$ and has nonnegative off-$i$ entries. -/
theorem exists_isPolytopeVertexTangentCoeff_iff_normalEqSol {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    (hX : Function.Injective (augVertexMatrix X).mulVec) (f : Fin n → ℝ) (i : Fin ℓ₁) :
    (∃ α, IsPolytopeVertexTangentCoeff X f i α) ↔
      augVertexMatrix X *ᵥ normalEqSol X f = augFieldVec f ∧ ∀ j ≠ i, 0 ≤ normalEqSol X f j := by
  refine ⟨?_, fun h ↦ ⟨normalEqSol X f, (isPolytopeVertexTangentCoeff_iff_aug X f i _).2 h⟩⟩
  rintro ⟨α, hα⟩
  obtain ⟨heq, hnonneg⟩ := (isPolytopeVertexTangentCoeff_iff_aug X f i α).1 hα
  obtain rfl := eq_normalEqSol_of_aug_mulVec_eq hX heq
  exact ⟨heq, hnonneg⟩

/-- Assuming $\tilde{X}\alpha = \tilde{f}$ is solvable, model `(17)` is feasible iff the unique
normal-equation solution satisfies $\alpha_j^{(i)} \ge 0$ for all $j \neq i$ (lines 550–556). -/
theorem exists_isPolytopeVertexTangentCoeff_iff_normalEqSol_nonneg {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    (hX : Function.Injective (augVertexMatrix X).mulVec) {f : Fin n → ℝ}
    (hsol : ∃ α₀, augVertexMatrix X *ᵥ α₀ = augFieldVec f) (i : Fin ℓ₁) :
    (∃ α, IsPolytopeVertexTangentCoeff X f i α) ↔ ∀ j ≠ i, 0 ≤ normalEqSol X f j := by
  obtain ⟨α₀, hα₀⟩ := hsol
  obtain rfl := eq_normalEqSol_of_aug_mulVec_eq hX hα₀
  rw [exists_isPolytopeVertexTangentCoeff_iff_normalEqSol hX f i]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hα₀, h⟩⟩

end AugmentedSystem

/-! ### 3. LP Dual `(18)` and Primal-Dual Slack System `(19)` -/

section DualAndSlacks

variable {n ℓ₁ : ℕ}

/-- Dual feasibility for problem `(18)` (lines 582–588):
$(\tilde{x}^i)^\top y = 0$ and $(\tilde{x}^j)^\top y \le 0$ for all $j \neq i$. -/
@[expose] def IsDualFeasible18 (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (i : Fin ℓ₁)
    (y : Fin n ⊕ Unit → ℝ) : Prop :=
  ((augVertexMatrix X)ᵀ *ᵥ y) i = 0 ∧ ∀ j ≠ i, ((augVertexMatrix X)ᵀ *ᵥ y) j ≤ 0

lemma isDualFeasible18_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (i : Fin ℓ₁)
    (y : Fin n ⊕ Unit → ℝ) :
    IsDualFeasible18 X i y =
      (((augVertexMatrix X)ᵀ *ᵥ y) i = 0 ∧ ∀ j ≠ i, ((augVertexMatrix X)ᵀ *ᵥ y) j ≤ 0) := rfl

@[simp, grind =] lemma isDualFeasible18_iff {X : Matrix (Fin n) (Fin ℓ₁) ℝ} {i : Fin ℓ₁}
    {y : Fin n ⊕ Unit → ℝ} :
    IsDualFeasible18 X i y ↔
      ((augVertexMatrix X)ᵀ *ᵥ y) i = 0 ∧ ∀ j ≠ i, ((augVertexMatrix X)ᵀ *ᵥ y) j ≤ 0 := Iff.rfl

/-- Dual optimality for problem `(18)`: maximizing $\tilde{f}^\top y$ over dual-feasible $y$. -/
@[expose] def IsDualOptimal18 (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (y : Fin n ⊕ Unit → ℝ) : Prop :=
  IsDualFeasible18 X i y ∧ ∀ y', IsDualFeasible18 X i y' → augFieldVec f ⬝ᵥ y' ≤ augFieldVec f ⬝ᵥ y

lemma isDualOptimal18_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (y : Fin n ⊕ Unit → ℝ) :
    IsDualOptimal18 X f i y =
      (IsDualFeasible18 X i y ∧
        ∀ y', IsDualFeasible18 X i y' → augFieldVec f ⬝ᵥ y' ≤ augFieldVec f ⬝ᵥ y) := rfl

@[simp, grind =] lemma isDualOptimal18_iff {X : Matrix (Fin n) (Fin ℓ₁) ℝ} {f : Fin n → ℝ}
    {i : Fin ℓ₁} {y : Fin n ⊕ Unit → ℝ} :
    IsDualOptimal18 X f i y ↔
      IsDualFeasible18 X i y ∧
        ∀ y', IsDualFeasible18 X i y' → augFieldVec f ⬝ᵥ y' ≤ augFieldVec f ⬝ᵥ y := Iff.rfl

/-- Weak duality between primal feasibility `(17)` and dual feasibility `(18)`:
$\tilde{f}^\top y \le 0$. -/
theorem weak_duality_17_18 {X : Matrix (Fin n) (Fin ℓ₁) ℝ} {f : Fin n → ℝ} {i : Fin ℓ₁}
    {α : Fin ℓ₁ → ℝ} {y : Fin n ⊕ Unit → ℝ} (hα : IsPolytopeVertexTangentCoeff X f i α)
    (hy : IsDualFeasible18 X i y) : augFieldVec f ⬝ᵥ y ≤ 0 := by
  obtain ⟨haug, hnonneg⟩ := (isPolytopeVertexTangentCoeff_iff_aug X f i α).1 hα
  rw [← haug, dotProduct_comm (augVertexMatrix X *ᵥ α), dotProduct_mulVec, ← mulVec_transpose,
    dotProduct]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hy.1, zero_mul, zero_add]
  refine Finset.sum_nonpos fun j hj ↦ ?_
  have hne := Finset.ne_of_mem_erase hj
  exact mul_nonpos_of_nonpos_of_nonneg (hy.2 j hne) (hnonneg j hne)

private def dualConstraintLinear (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (i : Fin ℓ₁) :
    {j : Fin ℓ₁ // j ≠ i} ⊕ Unit ⊕ Unit → (Fin n ⊕ Unit → ℝ) →ₗ[ℝ] ℝ
  | Sum.inl j =>
    { toFun := fun y ↦ -(((augVertexMatrix X)ᵀ *ᵥ y) j.1)
      map_add' := fun y₁ y₂ ↦ by simp [mulVec_add]; ring
      map_smul' := fun c y ↦ by simp [mulVec_smul] }
  | Sum.inr (Sum.inl _) =>
    { toFun := fun y ↦ ((augVertexMatrix X)ᵀ *ᵥ y) i
      map_add' := fun y₁ y₂ ↦ by simp [mulVec_add]
      map_smul' := fun c y ↦ by simp [mulVec_smul] }
  | Sum.inr (Sum.inr _) =>
    { toFun := fun y ↦ -(((augVertexMatrix X)ᵀ *ᵥ y) i)
      map_add' := fun y₁ y₂ ↦ by simp [mulVec_add]; ring
      map_smul' := fun c y ↦ by simp [mulVec_smul] }

private def negAugFieldLinear (f : Fin n → ℝ) : (Fin n ⊕ Unit → ℝ) →ₗ[ℝ] ℝ where
  toFun y := -(augFieldVec f ⬝ᵥ y)
  map_add' y₁ y₂ := by simp [dotProduct_add]; ring
  map_smul' c y := by simp [dotProduct_smul]

/-- Farkas / strong duality characterization of model `(17)` feasibility via dual `(18)`. -/
theorem strong_duality_17_18_iff (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁) :
    (∃ α, IsPolytopeVertexTangentCoeff X f i α) ↔
      ∀ y, IsDualFeasible18 X i y → augFieldVec f ⬝ᵥ y ≤ 0 := by
  refine ⟨fun ⟨α, hα⟩ y hy ↦ weak_duality_17_18 hα hy, fun hdual ↦ ?_⟩
  let φ : {j : Fin ℓ₁ // j ≠ i} ⊕ Unit ⊕ Unit → StrongDual ℝ (Fin n ⊕ Unit → ℝ) :=
    fun k ↦ (dualConstraintLinear X i k).toContinuousLinearMap
  let ψ : StrongDual ℝ (Fin n ⊕ Unit → ℝ) := (negAugFieldLinear f).toContinuousLinearMap
  obtain ⟨c, hc_nonneg, hcsum⟩ := exists_nonneg_sum_smul_eq_of_forall_nonneg φ ψ fun y hy ↦ by
    have hfeas : IsDualFeasible18 X i y := by
      refine ⟨?_, fun j hj ↦ ?_⟩
      · have h1 : 0 ≤ ((augVertexMatrix X)ᵀ *ᵥ y) i := hy (Sum.inr (Sum.inl ()))
        have h2 : 0 ≤ -(((augVertexMatrix X)ᵀ *ᵥ y) i) := hy (Sum.inr (Sum.inr ()))
        linarith
      · have h3 : 0 ≤ -(((augVertexMatrix X)ᵀ *ᵥ y) j) := hy (Sum.inl ⟨j, hj⟩)
        linarith
    have hle := hdual y hfeas
    change 0 ≤ -(augFieldVec f ⬝ᵥ y)
    linarith
  let α : Fin ℓ₁ → ℝ := fun j ↦
    if hj : j = i then c (Sum.inr (Sum.inr ())) - c (Sum.inr (Sum.inl ()))
    else c (Sum.inl ⟨j, hj⟩)
  refine ⟨α, (isPolytopeVertexTangentCoeff_iff_aug X f i α).2 ⟨funext fun r ↦ ?_, fun j hj ↦ ?_⟩⟩
  · have heval :
        -(∑ x : {j : Fin ℓ₁ // j ≠ i}, c (Sum.inl x) * augVertexMatrix X r x.1) +
          (c (Sum.inr (Sum.inl ())) * augVertexMatrix X r i -
            c (Sum.inr (Sum.inr ())) * augVertexMatrix X r i) =
          -augFieldVec f r := by
      have h0 := congrArg (fun L : StrongDual ℝ (Fin n ⊕ Unit → ℝ) ↦ L (Pi.single r 1)) hcsum
      cases r with
      | inl r =>
        simpa [Fintype.sum_sum_type, φ, ψ, dualConstraintLinear, negAugFieldLinear, mulVec,
          transpose_apply, dotProduct, Pi.single_apply, mul_neg, Finset.sum_neg_distrib,
          sub_eq_add_neg] using h0
      | inr u =>
        simpa [Fintype.sum_sum_type, φ, ψ, dualConstraintLinear, negAugFieldLinear, mulVec,
          transpose_apply, dotProduct, Pi.single_apply, mul_neg, Finset.sum_neg_distrib,
          sub_eq_add_neg] using h0
    have hmul : (augVertexMatrix X *ᵥ α) r =
        (c (Sum.inr (Sum.inr ())) - c (Sum.inr (Sum.inl ()))) * augVertexMatrix X r i +
          ∑ j : {j : Fin ℓ₁ // j ≠ i}, c (Sum.inl j) * augVertexMatrix X r j.1 := by
      simp only [mulVec, dotProduct]
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ augVertexMatrix X r j * α j)
          (Finset.mem_univ i)]
      simp only [α, dite_true]
      rw [mul_comm (augVertexMatrix X r i)]
      congr 1
      refine Finset.sum_bij (fun x hx ↦ ⟨x, Finset.ne_of_mem_erase hx⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩, rfl⟩) fun j hj ↦ ?_
      have hne := Finset.ne_of_mem_erase hj
      simp only [hne, dite_false, mul_comm]
    change (augVertexMatrix X *ᵥ α) r = _ at hmul
    linarith
  · simp [α, hj, hc_nonneg (Sum.inl ⟨j, hj⟩)]

/-- Primal-dual slack optimality system `(19)` (lines 594–598) with zero duality gap
$\tilde{f}^\top y = 0$. -/
@[expose] def IsPrimalDualSlack19 (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (α : Fin ℓ₁ → ℝ) (y : Fin n ⊕ Unit → ℝ) (s : Fin ℓ₁ → ℝ) : Prop :=
  augVertexMatrix X *ᵥ α = augFieldVec f ∧
    ((augVertexMatrix X)ᵀ *ᵥ y) i = 0 ∧
    (∀ j ≠ i, ((augVertexMatrix X)ᵀ *ᵥ y) j + s j = 0) ∧
    (∀ j ≠ i, 0 ≤ α j) ∧
    (∀ j ≠ i, 0 ≤ s j) ∧
    augFieldVec f ⬝ᵥ y = 0

lemma isPrimalDualSlack19_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (α : Fin ℓ₁ → ℝ) (y : Fin n ⊕ Unit → ℝ) (s : Fin ℓ₁ → ℝ) :
    IsPrimalDualSlack19 X f i α y s =
      (augVertexMatrix X *ᵥ α = augFieldVec f ∧
        ((augVertexMatrix X)ᵀ *ᵥ y) i = 0 ∧
        (∀ j ≠ i, ((augVertexMatrix X)ᵀ *ᵥ y) j + s j = 0) ∧
        (∀ j ≠ i, 0 ≤ α j) ∧
        (∀ j ≠ i, 0 ≤ s j) ∧
        augFieldVec f ⬝ᵥ y = 0) := rfl

@[simp, grind =] lemma isPrimalDualSlack19_iff {X : Matrix (Fin n) (Fin ℓ₁) ℝ} {f : Fin n → ℝ}
    {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ} {y : Fin n ⊕ Unit → ℝ} {s : Fin ℓ₁ → ℝ} :
    IsPrimalDualSlack19 X f i α y s ↔
      augVertexMatrix X *ᵥ α = augFieldVec f ∧
        ((augVertexMatrix X)ᵀ *ᵥ y) i = 0 ∧
        (∀ j ≠ i, ((augVertexMatrix X)ᵀ *ᵥ y) j + s j = 0) ∧
        (∀ j ≠ i, 0 ≤ α j) ∧
        (∀ j ≠ i, 0 ≤ s j) ∧
        augFieldVec f ⬝ᵥ y = 0 := Iff.rfl

theorem IsPrimalDualSlack19.to_isPolytopeVertexTangentCoeff {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ} {y : Fin n ⊕ Unit → ℝ} {s : Fin ℓ₁ → ℝ}
    (h : IsPrimalDualSlack19 X f i α y s) : IsPolytopeVertexTangentCoeff X f i α :=
  (isPolytopeVertexTangentCoeff_iff_aug X f i α).2 ⟨h.1, h.2.2.2.1⟩

theorem IsPrimalDualSlack19.to_isDualFeasible18 {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ} {y : Fin n ⊕ Unit → ℝ} {s : Fin ℓ₁ → ℝ}
    (h : IsPrimalDualSlack19 X f i α y s) : IsDualFeasible18 X i y :=
  ⟨h.2.1, fun j hj ↦ by linarith [h.2.2.1 j hj, h.2.2.2.2.1 j hj]⟩

/-- Complementary slackness $\alpha_j^{(i)} s_j^{(i)} = 0$ ($j \neq i$) follows automatically
from `IsPrimalDualSlack19`. -/
theorem IsPrimalDualSlack19.compl_slackness {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ} {y : Fin n ⊕ Unit → ℝ} {s : Fin ℓ₁ → ℝ}
    (h : IsPrimalDualSlack19 X f i α y s) {j : Fin ℓ₁} (hj : j ≠ i) : α j * s j = 0 := by
  have hsum : ∑ k ∈ Finset.univ.erase i, α k * s k = 0 := by
    have h0 := h.2.2.2.2.2
    rw [← h.1, dotProduct_comm (augVertexMatrix X *ᵥ α), dotProduct_mulVec, ← mulVec_transpose,
      dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      h.2.1, zero_mul, zero_add] at h0
    have heq : ∑ k ∈ Finset.univ.erase i, α k * s k =
        -(∑ k ∈ Finset.univ.erase i, ((augVertexMatrix X)ᵀ *ᵥ y) k * α k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_ne := Finset.ne_of_mem_erase hk
      have hsk : s k = -((augVertexMatrix X)ᵀ *ᵥ y) k := by linarith [h.2.2.1 k hk_ne]
      rw [hsk]; ring
    linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
    mul_nonneg (h.2.2.2.1 k (Finset.ne_of_mem_erase hk))
      (h.2.2.2.2.1 k (Finset.ne_of_mem_erase hk))).1 hsum j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

theorem IsPrimalDualSlack19.to_isDualOptimal18 {X : Matrix (Fin n) (Fin ℓ₁) ℝ}
    {f : Fin n → ℝ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ} {y : Fin n ⊕ Unit → ℝ} {s : Fin ℓ₁ → ℝ}
    (h : IsPrimalDualSlack19 X f i α y s) : IsDualOptimal18 X f i y :=
  ⟨h.to_isDualFeasible18, fun _ hy' ↦
    (weak_duality_17_18 h.to_isPolytopeVertexTangentCoeff hy').trans h.2.2.2.2.2.ge⟩

/-- Model `(17)` is feasible if and only if the primal-dual slack system `(19)` is solvable. -/
theorem exists_isPolytopeVertexTangentCoeff_iff_exists_isPrimalDualSlack19
    (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁) :
    (∃ α, IsPolytopeVertexTangentCoeff X f i α) ↔ ∃ α y s, IsPrimalDualSlack19 X f i α y s := by
  refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨α, _, _, h⟩ ↦ ⟨α, h.to_isPolytopeVertexTangentCoeff⟩⟩
  obtain ⟨haug, hnonneg⟩ := (isPolytopeVertexTangentCoeff_iff_aug X f i α).1 hα
  exact ⟨α, 0, 0, haug, by simp, fun j _ ↦ by simp, hnonneg, fun _ _ ↦ le_rfl, by simp⟩

end DualAndSlacks

/-! ### 4. Quadratic Optimization Model `(20)`, LICQ, and KKT `(22)`–`(25)` -/

section QuadraticModel

variable {n ℓ₁ : ℕ}

/-- Quadratic objective $\frac{1}{2}\|X\alpha^{(i)} - f\|_2^2$ of model `(20)`. -/
@[expose] def qpObj (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (α : Fin ℓ₁ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ r : Fin n, ((X *ᵥ α) r - f r) ^ 2

lemma qpObj_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (α : Fin ℓ₁ → ℝ) :
    qpObj X f α = (1 / 2 : ℝ) * ∑ r : Fin n, ((X *ᵥ α) r - f r) ^ 2 := rfl

theorem qpObj_eq_half_norm_sq (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (α : Fin ℓ₁ → ℝ) :
    qpObj X f α = (1 / 2 : ℝ) * ‖WithLp.toLp 2 (X *ᵥ α - f)‖ ^ 2 := by
  rw [qpObj_def, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem qpObj_nonneg (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (α : Fin ℓ₁ → ℝ) :
    0 ≤ qpObj X f α := by
  rw [qpObj_def]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Feasible set $\{\alpha \in \mathbb{R}^{\ell_1} \mid e^\top \alpha = 0,\ \alpha_j \ge 0\
(j \neq i)\}$ of the quadratic program `(20)`. -/
@[expose] def qpFeasible (ℓ₁ : ℕ) (i : Fin ℓ₁) : Set (Fin ℓ₁ → ℝ) :=
  {α : Fin ℓ₁ → ℝ | Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧ ∀ j ≠ i, 0 ≤ α j}

lemma qpFeasible_def (ℓ₁ : ℕ) (i : Fin ℓ₁) :
    qpFeasible ℓ₁ i = {α : Fin ℓ₁ → ℝ | Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧ ∀ j ≠ i, 0 ≤ α j} := rfl

@[simp, grind =] lemma mem_qpFeasible_iff {ℓ₁ : ℕ} {i : Fin ℓ₁} {α : Fin ℓ₁ → ℝ} :
    α ∈ qpFeasible ℓ₁ i ↔ Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧ ∀ j ≠ i, 0 ≤ α j := Iff.rfl

/-- Unconditional feasibility of `(20)`: $\alpha = 0$ is always feasible. -/
theorem zero_mem_qpFeasible (ℓ₁ : ℕ) (i : Fin ℓ₁) : (0 : Fin ℓ₁ → ℝ) ∈ qpFeasible ℓ₁ i := by
  simp

private def edgeRays (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (i : Fin ℓ₁) :
    Fin ℓ₁ → EuclideanSpace ℝ (Fin n) :=
  fun j ↦ WithLp.toLp 2 (fun r ↦ X r j - X r i)

private lemma image_qpFeasible_eq_fgSpan (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (i : Fin ℓ₁) :
    (fun α : Fin ℓ₁ → ℝ ↦ WithLp.toLp 2 (X *ᵥ α)) '' qpFeasible ℓ₁ i =
      (ProperCone.fgSpan (edgeRays X i) : Set (EuclideanSpace ℝ (Fin n))) := by
  ext z
  simp only [mem_image, mem_qpFeasible_iff, SetLike.mem_coe, ProperCone.mem_fgSpan_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨α, ⟨he, hnonneg⟩, rfl⟩
    let lam : Fin ℓ₁ → ℝ := fun j ↦ if j = i then 0 else α j
    refine ⟨lam, fun j ↦ ?_, ?_⟩
    · by_cases hj : j = i
      · simp [lam, hj]
      · simp [lam, hj, hnonneg j hj]
    · have hhom : homogenizeVertexCoeff i α = α := by
        ext j
        by_cases hj : j = i
        · have hsum : ∑ k : Fin ℓ₁, α k = 0 := by simpa using he
          rw [hj, homogenizeVertexCoeff_self]
          linarith [Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)]
        · exact homogenizeVertexCoeff_of_ne i α hj
      ext r
      have hmul : (X *ᵥ α) r =
          ∑ j ∈ Finset.univ.erase i, α j * (X r j - X r i) := by
        have h1 : X *ᵥ α = X *ᵥ homogenizeVertexCoeff i α := congrArg (X *ᵥ ·) hhom.symm
        rw [congrFun h1 r, mulVec_homogenizeVertexCoeff]
        simp [Finset.sum_apply, smul_eq_mul]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        edgeRays, lam]
      rw [hmul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [Finset.ne_of_mem_erase hj]
  · rintro ⟨lam, hlam, rfl⟩
    refine ⟨homogenizeVertexCoeff i lam,
      ⟨onesVec_dotProduct_homogenizeVertexCoeff i lam, fun j hj ↦ ?_⟩, ?_⟩
    · rw [homogenizeVertexCoeff_of_ne i lam hj]; exact hlam j
    · ext r
      rw [mulVec_homogenizeVertexCoeff]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        edgeRays]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp

/-- Unconditional attainment of a global minimizer for the quadratic model `(20)` (lines 608–611),
proved via Hilbert projection onto the closed convex cone $\{X\alpha \mid \alpha \in
\mathrm{qpFeasible}\}$. -/
theorem exists_qp_minimizer (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁) :
    ∃ αStar ∈ qpFeasible ℓ₁ i, ∀ α ∈ qpFeasible ℓ₁ i, qpObj X f αStar ≤ qpObj X f α := by
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    (ProperCone.fgSpan (edgeRays X i) : Set (EuclideanSpace ℝ (Fin n)))
  have hne : S.Nonempty := ⟨0, (ProperCone.fgSpan (edgeRays X i)).zero_mem⟩
  have hcomp : IsComplete S := (ProperCone.fgSpan (edgeRays X i)).isClosed.isComplete
  have hconv : Convex ℝ S := (ProperCone.fgSpan (edgeRays X i)).convex
  obtain ⟨zStar, hzS, hzmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hcomp hconv (WithLp.toLp 2 f)
  have hzmem : zStar ∈ (fun α : Fin ℓ₁ → ℝ ↦ WithLp.toLp 2 (X *ᵥ α)) '' qpFeasible ℓ₁ i := by
    rw [image_qpFeasible_eq_fgSpan]; exact hzS
  obtain ⟨αStar, hαStar, rfl⟩ := hzmem
  refine ⟨αStar, hαStar, fun α hα ↦ ?_⟩
  have hzα : WithLp.toLp 2 (X *ᵥ α) ∈ S := by
    change WithLp.toLp 2 (X *ᵥ α) ∈
      (ProperCone.fgSpan (edgeRays X i) : Set (EuclideanSpace ℝ (Fin n)))
    rw [← image_qpFeasible_eq_fgSpan]; exact ⟨α, hα, rfl⟩
  have hbdd : BddBelow (Set.range fun w : S ↦ ‖WithLp.toLp 2 f - (w : EuclideanSpace ℝ (Fin n))‖) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hnorm : ‖WithLp.toLp 2 f - WithLp.toLp 2 (X *ᵥ αStar)‖ ≤
      ‖WithLp.toLp 2 f - WithLp.toLp 2 (X *ᵥ α)‖ := by
    rw [hzmin]; exact ciInf_le hbdd ⟨WithLp.toLp 2 (X *ᵥ α), hzα⟩
  have hnorm' : ‖WithLp.toLp 2 (X *ᵥ αStar - f)‖ ≤ ‖WithLp.toLp 2 (X *ᵥ α - f)‖ := by
    have h1 : WithLp.toLp 2 (X *ᵥ αStar - f) = -(WithLp.toLp 2 f - WithLp.toLp 2 (X *ᵥ αStar)) := by
      ext r; simp
    have h2 : WithLp.toLp 2 (X *ᵥ α - f) = -(WithLp.toLp 2 f - WithLp.toLp 2 (X *ᵥ α)) := by
      ext r; simp
    rw [h1, h2, norm_neg, norm_neg]; exact hnorm
  rw [qpObj_eq_half_norm_sq, qpObj_eq_half_norm_sq]
  gcongr

theorem qpObj_eq_zero_iff (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (α : Fin ℓ₁ → ℝ) :
    qpObj X f α = 0 ↔ X *ᵥ α = f := by
  rw [qpObj_eq_half_norm_sq]
  simp [sub_eq_zero]

theorem qpObj_pos_iff (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (α : Fin ℓ₁ → ℝ) :
    0 < qpObj X f α ↔ X *ᵥ α ≠ f := by
  rw [← not_iff_not, not_lt, le_iff_eq_or_lt]
  simp [qpObj_eq_zero_iff, not_lt_of_ge (qpObj_nonneg X f α)]

/-- The quadratic model `(20)` attains objective value `0` if and only if model `(17)` is
feasible (lines 612–614). -/
theorem exists_qpFeasible_qpObj_eq_zero_iff (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (i : Fin ℓ₁) :
    (∃ α ∈ qpFeasible ℓ₁ i, qpObj X f α = 0) ↔ ∃ α, IsPolytopeVertexTangentCoeff X f i α := by
  simp only [mem_qpFeasible_iff, qpObj_eq_zero_iff, isPolytopeVertexTangentCoeff_iff]
  tauto

/-- When model `(17)` is infeasible, every feasible point (and in particular every optimal
solution) of `(20)` has strictly positive objective value (lines 614–617). -/
theorem qp_optimal_pos_of_infeasible {X : Matrix (Fin n) (Fin ℓ₁) ℝ} {f : Fin n → ℝ}
    {i : Fin ℓ₁} (hinfeas : ¬ ∃ α, IsPolytopeVertexTangentCoeff X f i α) {αStar : Fin ℓ₁ → ℝ}
    (hfeas : αStar ∈ qpFeasible ℓ₁ i) : 0 < qpObj X f αStar := by
  rw [qpObj_pos_iff]
  intro hmul
  exact hinfeas ⟨αStar, hmul, hfeas.1, hfeas.2⟩

/-- Lagrangian `(21)` of the quadratic model `(20)` (lines 622–625):
$L(\alpha, \eta) = \frac{1}{2}\|X\alpha - f\|_2^2 + \eta_i e^\top\alpha -
\sum_{j \neq i} \eta_j \alpha_j$. -/
@[expose] def qpLagrangian (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (α η : Fin ℓ₁ → ℝ) : ℝ :=
  qpObj X f α + η i * (Matrix.onesVec ℓ₁ ⬝ᵥ α) - ∑ j ∈ Finset.univ.erase i, η j * α j

lemma qpLagrangian_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (α η : Fin ℓ₁ → ℝ) :
    qpLagrangian X f i α η =
      qpObj X f α + η i * (Matrix.onesVec ℓ₁ ⬝ᵥ α) - ∑ j ∈ Finset.univ.erase i, η j * α j := rfl

/-- Karush–Kuhn–Tucker conditions `(22)`–`(25)` for the quadratic program `(20)`
(lines 635–642), with $\eta^{(i)}(\uparrow_i 0) = \mathrm{Function.update}\ \eta\ i\ 0$. -/
@[expose] def IsQPKKTPoint (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (α η : Fin ℓ₁ → ℝ) : Prop :=
  (Xᵀ *ᵥ (X *ᵥ α - f)) + η i • Matrix.onesVec ℓ₁ - Function.update η i 0 = 0 ∧
    Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧
    (∀ j ≠ i, 0 ≤ α j) ∧
    (∀ j ≠ i, 0 ≤ η j) ∧
    (∀ j ≠ i, η j * α j = 0)

lemma isQPKKTPoint_def (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (α η : Fin ℓ₁ → ℝ) :
    IsQPKKTPoint X f i α η =
      ((Xᵀ *ᵥ (X *ᵥ α - f)) + η i • Matrix.onesVec ℓ₁ - Function.update η i 0 = 0 ∧
        Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧
        (∀ j ≠ i, 0 ≤ α j) ∧
        (∀ j ≠ i, 0 ≤ η j) ∧
        (∀ j ≠ i, η j * α j = 0)) := rfl

@[simp, grind =] lemma isQPKKTPoint_iff {X : Matrix (Fin n) (Fin ℓ₁) ℝ} {f : Fin n → ℝ}
    {i : Fin ℓ₁} {α η : Fin ℓ₁ → ℝ} :
    IsQPKKTPoint X f i α η ↔
      (Xᵀ *ᵥ (X *ᵥ α - f)) + η i • Matrix.onesVec ℓ₁ - Function.update η i 0 = 0 ∧
        Matrix.onesVec ℓ₁ ⬝ᵥ α = 0 ∧
        (∀ j ≠ i, 0 ≤ α j) ∧
        (∀ j ≠ i, 0 ≤ η j) ∧
        (∀ j ≠ i, η j * α j = 0) := Iff.rfl

/-- Canonical `Optimization.NonlinearProgram` representation of model `(20)` on
`EuclideanSpace ℝ (Fin ℓ₁)`. -/
@[expose] def qpNonlinearProgram (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁) :
    NonlinearProgram (EuclideanSpace ℝ (Fin ℓ₁)) Unit {j : Fin ℓ₁ // j ≠ i} where
  obj αE := qpObj X f αE.ofLp
  eqCon _ αE := Matrix.onesVec ℓ₁ ⬝ᵥ αE.ofLp
  ineqCon j αE := αE.ofLp j.1

theorem qpNonlinearProgram_isFeasible_iff (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (i : Fin ℓ₁) (αE : EuclideanSpace ℝ (Fin ℓ₁)) :
    (qpNonlinearProgram X f i).IsFeasible αE ↔ αE.ofLp ∈ qpFeasible ℓ₁ i := by
  simp [NonlinearProgram.isFeasible_iff, qpNonlinearProgram]

theorem qpNonlinearProgram_lagrangian_eq (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (i : Fin ℓ₁) (αE : EuclideanSpace ℝ (Fin ℓ₁)) (η : Fin ℓ₁ → ℝ) :
    (qpNonlinearProgram X f i).lagrangian αE (fun _ ↦ -(η i)) (fun j ↦ η j.1) =
      qpLagrangian X f i αE.ofLp η := by
  rw [NonlinearProgram.lagrangian_apply, qpLagrangian_def]
  simp only [qpNonlinearProgram, Finset.univ_unique, Finset.sum_singleton, neg_mul, sub_neg_eq_add]
  congr 1
  rw [← Finset.sum_subtype (Finset.univ.erase i) (fun j ↦ by simp) (fun j ↦ η j * αE.ofLp j)]

private noncomputable def coordProj (k : Fin ℓ₁) : StrongDual ℝ (EuclideanSpace ℝ (Fin ℓ₁)) :=
  EuclideanSpace.proj (𝕜 := ℝ) k

private lemma coordProj_apply (k : Fin ℓ₁) (v : EuclideanSpace ℝ (Fin ℓ₁)) :
    coordProj k v = v k := rfl

private noncomputable def eqConGrad (ℓ₁ : ℕ) : StrongDual ℝ (EuclideanSpace ℝ (Fin ℓ₁)) :=
  ∑ k : Fin ℓ₁, coordProj k

private lemma hasFDerivAt_eqCon (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (u : Unit) (αE : EuclideanSpace ℝ (Fin ℓ₁)) :
    HasFDerivAt ((qpNonlinearProgram X f i).eqCon u) (eqConGrad ℓ₁) αE := by
  have heq : (qpNonlinearProgram X f i).eqCon u = ∑ k : Fin ℓ₁, ⇑(coordProj k) := by
    ext v; simp [qpNonlinearProgram, coordProj_apply]
  rw [heq]
  exact HasFDerivAt.sum fun k _ ↦ (coordProj k).hasFDerivAt

private lemma fderiv_eqCon (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (u : Unit) (αE : EuclideanSpace ℝ (Fin ℓ₁)) :
    fderiv ℝ ((qpNonlinearProgram X f i).eqCon u) αE = eqConGrad ℓ₁ :=
  (hasFDerivAt_eqCon X f i u αE).fderiv

private lemma fderiv_ineqCon (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (j : {j : Fin ℓ₁ // j ≠ i}) (αE : EuclideanSpace ℝ (Fin ℓ₁)) :
    fderiv ℝ ((qpNonlinearProgram X f i).ineqCon j) αE = coordProj j.1 :=
  (coordProj j.1).hasFDerivAt.fderiv

private noncomputable def objGrad (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (α : Fin ℓ₁ → ℝ) : StrongDual ℝ (EuclideanSpace ℝ (Fin ℓ₁)) :=
  ∑ k : Fin ℓ₁, ((Xᵀ *ᵥ (X *ᵥ α - f)) k) • coordProj k

private lemma hasFDerivAt_qpObj (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (αE : EuclideanSpace ℝ (Fin ℓ₁)) :
    HasFDerivAt ((qpNonlinearProgram X f i).obj) (objGrad X f αE.ofLp) αE := by
  have hterm : ∀ r : Fin n, HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin ℓ₁) ↦ ((X *ᵥ v.ofLp) r - f r) ^ 2)
      ((2 * ((X *ᵥ αE.ofLp) r - f r)) • ∑ k : Fin ℓ₁, X r k • coordProj k) αE := by
    intro r
    have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin ℓ₁) ↦ (X *ᵥ v.ofLp) r - f r)
        (∑ k : Fin ℓ₁, X r k • coordProj k) αE := by
      have hsum : (fun v : EuclideanSpace ℝ (Fin ℓ₁) ↦ (X *ᵥ v.ofLp) r - f r) =
          fun v ↦ (∑ k : Fin ℓ₁, ⇑(X r k • coordProj k)) v - f r := by
        ext v; simp [mulVec, dotProduct, coordProj_apply, smul_eq_mul]
      rw [hsum]
      exact (HasFDerivAt.sum fun k _ ↦ (coordProj k).hasFDerivAt.const_smul (X r k)).sub_const _
    simpa [pow_one] using hlin.pow 2
  have hsum : HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin ℓ₁) ↦ (1 / 2 : ℝ) * ∑ r : Fin n, ((X *ᵥ v.ofLp) r - f r) ^ 2)
      ((1 / 2 : ℝ) • ∑ r : Fin n,
        (2 * ((X *ᵥ αE.ofLp) r - f r)) • ∑ k : Fin ℓ₁, X r k • coordProj k) αE := by
    simpa [Finset.sum_apply] using (HasFDerivAt.sum fun r _ ↦ hterm r).const_mul (1 / 2 : ℝ)
  have hder : (1 / 2 : ℝ) • ∑ r : Fin n,
      (2 * ((X *ᵥ αE.ofLp) r - f r)) • ∑ k : Fin ℓ₁, X r k • coordProj k =
      objGrad X f αE.ofLp := by
    ext v
    simp only [objGrad, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, coordProj_apply, mulVec_transpose, vecMul, dotProduct]
    change (1 / 2 : ℝ) * ∑ r : Fin n,
        2 * ((X *ᵥ αE.ofLp) r - f r) * ∑ k : Fin ℓ₁, X r k * v.ofLp k =
      ∑ k : Fin ℓ₁, (∑ r : Fin n, ((X *ᵥ αE.ofLp) r - f r) * X r k) * v.ofLp k
    calc
      (1 / 2 : ℝ) * ∑ r : Fin n,
          2 * ((X *ᵥ αE.ofLp) r - f r) * ∑ k : Fin ℓ₁, X r k * v.ofLp k
        = ∑ r : Fin n, ∑ k : Fin ℓ₁, ((X *ᵥ αE.ofLp) r - f r) * (X r k * v.ofLp k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ k : Fin ℓ₁, ∑ r : Fin n, ((X *ᵥ αE.ofLp) r - f r) * (X r k * v.ofLp k) :=
          Finset.sum_comm
      _ = ∑ k : Fin ℓ₁, (∑ r : Fin n, ((X *ᵥ αE.ofLp) r - f r) * X r k) * v.ofLp k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
  exact hder ▸ hsum

/-- Linear independence constraint qualification (LICQ) holds unconditionally at every point
for the quadratic optimization model `(20)` (lines 632–633). -/
theorem qpNonlinearProgram_hasLICQ (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (i : Fin ℓ₁)
    (αE : EuclideanSpace ℝ (Fin ℓ₁)) :
    (qpNonlinearProgram X f i).HasLICQ αE := by
  rw [NonlinearProgram.hasLICQ_iff_forall_sum_eq_zero]
  intro μ lam _ hsum
  simp only [fderiv_eqCon, fderiv_ineqCon, Finset.univ_unique, Finset.sum_singleton] at hsum
  have hi := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin ℓ₁)) ↦
    L (EuclideanSpace.single i (1 : ℝ))) hsum
  simp only [add_apply, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, eqConGrad, coordProj_apply, PiLp.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, zero_apply] at hi
  have hzero_off : ∀ j : {j : Fin ℓ₁ // j ≠ i}, lam j * (if j.1 = i then (1 : ℝ) else 0) = 0 :=
    fun j ↦ by simp [j.2]
  simp only [hzero_off, Finset.sum_const_zero, add_zero] at hi
  refine ⟨funext fun _ ↦ hi, funext fun j ↦ ?_⟩
  have hj := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin ℓ₁)) ↦
    L (EuclideanSpace.single j.1 (1 : ℝ))) hsum
  simp only [hi, zero_smul, zero_add, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, coordProj_apply, PiLp.single_apply, zero_apply] at hj
  have hsingle : ∀ k : {k : Fin ℓ₁ // k ≠ i},
      lam k * (if k.1 = j.1 then (1 : ℝ) else 0) = if k = j then lam j else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · have hkval : k.1 ≠ j.1 := fun h ↦ hkj (Subtype.ext h)
      simp [hkj, hkval]
  simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
  exact hj

/-- Exact equivalence between `NonlinearProgram.IsKKTPoint` and the paper's KKT system
`(22)`–`(25)` (`IsQPKKTPoint`). -/
theorem qpNonlinearProgram_isKKTPoint_iff (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (i : Fin ℓ₁) (αE : EuclideanSpace ℝ (Fin ℓ₁)) (η : Fin ℓ₁ → ℝ) :
    (qpNonlinearProgram X f i).IsKKTPoint αE (fun _ ↦ -(η i)) (fun j ↦ η j.1) ↔
      IsQPKKTPoint X f i αE.ofLp η := by
  rw [NonlinearProgram.isKKTPoint_iff, qpNonlinearProgram_isFeasible_iff, mem_qpFeasible_iff,
    isQPKKTPoint_iff]
  have hobj : fderiv ℝ ((qpNonlinearProgram X f i).obj) αE = objGrad X f αE.ofLp :=
    (hasFDerivAt_qpObj X f i αE).fderiv
  have hstat :
      (fderiv ℝ ((qpNonlinearProgram X f i).obj) αE -
        (∑ u : Unit, (-(η i)) • fderiv ℝ ((qpNonlinearProgram X f i).eqCon u) αE) -
        ∑ j : {j : Fin ℓ₁ // j ≠ i}, η j.1 • fderiv ℝ ((qpNonlinearProgram X f i).ineqCon j) αE =
        0) ↔
      (Xᵀ *ᵥ (X *ᵥ αE.ofLp - f)) + η i • Matrix.onesVec ℓ₁ - Function.update η i 0 = 0 := by
    rw [hobj]
    simp only [fderiv_eqCon, fderiv_ineqCon, Finset.univ_unique, Finset.sum_singleton]
    refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ ?_⟩
    · have hk := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin ℓ₁)) ↦
        L (EuclideanSpace.single k (1 : ℝ))) h
      simp only [sub_apply, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, objGrad, eqConGrad, coordProj_apply, PiLp.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one, zero_apply] at hk
      by_cases hki : k = i
      · subst hki
        have hsum0 : (∑ j : {j : Fin ℓ₁ // j ≠ k}, if j.1 = k then η j.1 else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h j.2
        rw [hsum0] at hk
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.onesVec_apply, smul_eq_mul,
          mul_one, Function.update_self, sub_zero, Pi.zero_apply]
        linarith
      · have hsumk : (∑ j : {j : Fin ℓ₁ // j ≠ i}, if j.1 = k then η j.1 else 0) = η k := by
          have hsub : ∀ j : {j : Fin ℓ₁ // j ≠ i},
              (if j.1 = k then η j.1 else 0) = if j = ⟨k, hki⟩ then η k else 0 := by
            intro j
            by_cases hjk : j = ⟨k, hki⟩
            · subst hjk; simp
            · have hjval : j.1 ≠ k := fun hv ↦ hjk (Subtype.ext hv)
              simp [hjk, hjval]
          simp [hsub]
        rw [hsumk] at hk
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.onesVec_apply, smul_eq_mul,
          mul_one, Function.update_of_ne hki, Pi.zero_apply]
        linarith
    · ext v
      have hsum_v : ∑ k : Fin ℓ₁,
          ((Xᵀ *ᵥ (X *ᵥ αE.ofLp - f)) k + η i - Function.update η i 0 k) * v.ofLp k = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk := congrFun h k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.onesVec_apply, smul_eq_mul,
          mul_one, Pi.zero_apply] at hk
        rw [hk, zero_mul]
      simp only [sub_apply, FunLike.coe_smul, FunLike.coe_sum, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, objGrad, eqConGrad, coordProj_apply, zero_apply]
      have herase : ∑ j : {j : Fin ℓ₁ // j ≠ i}, η j.1 * v j.1 =
          ∑ k : Fin ℓ₁, Function.update η i 0 k * v k := by
        rw [← Finset.sum_subtype (Finset.univ.erase i) (fun j ↦ by simp)
          (fun j ↦ η j * v j), ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [Function.update_self, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [herase]
      change (∑ k : Fin ℓ₁, (Xᵀ *ᵥ (X *ᵥ αE.ofLp - f)) k * v.ofLp k) -
          (-(η i) * ∑ k : Fin ℓ₁, v.ofLp k) -
          ∑ k : Fin ℓ₁, Function.update η i 0 k * v.ofLp k = 0
      linarith [show ∑ k : Fin ℓ₁,
          ((Xᵀ *ᵥ (X *ᵥ αE.ofLp - f)) k + η i - Function.update η i 0 k) * v.ofLp k =
          (∑ k : Fin ℓ₁, (Xᵀ *ᵥ (X *ᵥ αE.ofLp - f)) k * v.ofLp k) -
          (-(η i) * ∑ k : Fin ℓ₁, v.ofLp k) -
          ∑ k : Fin ℓ₁, Function.update η i 0 k * v.ofLp k by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring]
  simp only [qpNonlinearProgram, Subtype.forall]
  tauto

private lemma qpObj_sub_eq (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ) (α α' : Fin ℓ₁ → ℝ) :
    qpObj X f α' - qpObj X f α =
      (Xᵀ *ᵥ (X *ᵥ α - f)) ⬝ᵥ (α' - α) + (1 / 2 : ℝ) * ∑ r : Fin n, ((X *ᵥ (α' - α)) r) ^ 2 := by
  simp only [qpObj_def]
  have h1 : (Xᵀ *ᵥ (X *ᵥ α - f)) ⬝ᵥ (α' - α) =
      ∑ r : Fin n, ((X *ᵥ α) r - f r) * (X *ᵥ (α' - α)) r := by
    calc
      (Xᵀ *ᵥ (X *ᵥ α - f)) ⬝ᵥ (α' - α)
        = ∑ k : Fin ℓ₁, (∑ r : Fin n, ((X *ᵥ α) r - f r) * X r k) * (α' - α) k := by
          simp [dotProduct, mulVec_transpose, vecMul]
      _ = ∑ k : Fin ℓ₁, ∑ r : Fin n, ((X *ᵥ α) r - f r) * (X r k * (α' - α) k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r : Fin n, ∑ k : Fin ℓ₁, ((X *ᵥ α) r - f r) * (X r k * (α' - α) k) := Finset.sum_comm
      _ = ∑ r : Fin n, ((X *ᵥ α) r - f r) * ∑ k : Fin ℓ₁, X r k * (α' - α) k := by
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum ..).symm
  rw [h1]
  have hdiff : ∀ r : Fin n, (X *ᵥ α') r - f r = ((X *ᵥ α) r - f r) + (X *ᵥ (α' - α)) r := by
    intro r; rw [mulVec_sub]; simp
  calc
    (1 / 2 : ℝ) * ∑ r : Fin n, ((X *ᵥ α') r - f r) ^ 2 -
        (1 / 2 : ℝ) * ∑ r : Fin n, ((X *ᵥ α) r - f r) ^ 2
      = ∑ r : Fin n, (((X *ᵥ α) r - f r) * (X *ᵥ (α' - α)) r +
          (1 / 2 : ℝ) * ((X *ᵥ (α' - α)) r) ^ 2) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hdiff r]; ring
    _ = (∑ r : Fin n, ((X *ᵥ α) r - f r) * (X *ᵥ (α' - α)) r) +
          (1 / 2 : ℝ) * ∑ r : Fin n, ((X *ᵥ (α' - α)) r) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- Necessity and sufficiency of KKT `(22)`–`(25)` for global optimality in the quadratic
program `(20)`. -/
theorem isQPKKTPoint_iff_isGlobalMin (X : Matrix (Fin n) (Fin ℓ₁) ℝ) (f : Fin n → ℝ)
    (i : Fin ℓ₁) (α : Fin ℓ₁ → ℝ) :
    (∃ η, IsQPKKTPoint X f i α η) ↔
      α ∈ qpFeasible ℓ₁ i ∧ ∀ α' ∈ qpFeasible ℓ₁ i, qpObj X f α ≤ qpObj X f α' := by
  refine ⟨?_, ?_⟩
  · rintro ⟨η, hstat, he, hα, hη, hcomp⟩
    refine ⟨⟨he, hα⟩, fun α' ⟨he', hα'⟩ ↦ ?_⟩
    have hgrad : Xᵀ *ᵥ (X *ᵥ α - f) = -(η i • Matrix.onesVec ℓ₁) + Function.update η i 0 := by
      ext k
      have hk := congrFun hstat k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hk
      simp only [Pi.add_apply, Pi.neg_apply]
      linarith
    have hdot1 : (-(η i • Matrix.onesVec ℓ₁)) ⬝ᵥ (α' - α) = 0 := by
      rw [neg_dotProduct, smul_dotProduct, dotProduct_sub, he', he, sub_self, smul_zero, neg_zero]
    have hdot2 : 0 ≤ (Function.update η i 0) ⬝ᵥ (α' - α) := by
      rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, zero_mul, zero_add]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      have hj_ne := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hj_ne, Pi.sub_apply]
      have hterm : η j * (α' j - α j) = η j * α' j := by linarith [hcomp j hj_ne]
      rw [hterm]
      exact mul_nonneg (hη j hj_ne) (hα' j hj_ne)
    have hquad : 0 ≤ (1 / 2 : ℝ) * ∑ r : Fin n, ((X *ᵥ (α' - α)) r) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsub := qpObj_sub_eq X f α α'
    rw [hgrad, add_dotProduct, hdot1, zero_add] at hsub
    linarith
  · rintro ⟨hfeas, hmin⟩
    let P := qpNonlinearProgram X f i
    let αE : EuclideanSpace ℝ (Fin ℓ₁) := WithLp.toLp 2 α
    have hPfeas : P.IsFeasible αE := (qpNonlinearProgram_isFeasible_iff X f i αE).2 hfeas
    have hPmin : IsLocalMinOn P.obj P.feasibleSet αE := by
      have hg : IsMinOn P.obj P.feasibleSet αE := fun v hv ↦
        hmin v.ofLp ((qpNonlinearProgram_isFeasible_iff X f i v).1 hv)
      exact hg.isLocalMinOn
    have hObj : DifferentiableAt ℝ P.obj αE := (hasFDerivAt_qpObj X f i αE).differentiableAt
    have hEq : ∀ u : Unit, ContDiffAt ℝ 1 (P.eqCon u) αE := fun u ↦ by
      have hlin : P.eqCon u = fun v : EuclideanSpace ℝ (Fin ℓ₁) ↦
          ∑ k : Fin ℓ₁, coordProj k v := by
        ext v; simp [P, qpNonlinearProgram, coordProj_apply]
      rw [hlin]
      exact (ContDiff.sum fun k _ ↦ (coordProj k).contDiff).contDiffAt
    have hIneq : ∀ j : {j : Fin ℓ₁ // j ≠ i}, ContDiffAt ℝ 1 (P.ineqCon j) αE := fun j ↦
      (coordProj j.1).contDiff.contDiffAt
    obtain ⟨μ, lam, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
      hPfeas hPmin hObj hEq hIneq (qpNonlinearProgram_hasLICQ X f i αE)
    let η : Fin ℓ₁ → ℝ := fun j ↦ if hj : j = i then -(μ ()) else lam ⟨j, hj⟩
    have hμ : (fun _ : Unit ↦ -(η i)) = μ := by ext _; simp [η]
    have hlam : (fun j : {j : Fin ℓ₁ // j ≠ i} ↦ η j.1) = lam := by
      ext j; simp [η, j.2]
    rw [← hμ, ← hlam] at hkkt
    exact ⟨η, (qpNonlinearProgram_isKKTPoint_iff X f i αE η).1 hkkt⟩

end QuadraticModel

/-! ### 5. Concrete `Fin 2` / `Fin 3` Joint Satisfiability and Infeasibility Witnesses -/

section Witnesses

private noncomputable def simplexVertMat : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1]]

private lemma injective_augSimplexVertMat :
    Function.Injective (augVertexMatrix simplexVertMat).mulVec := by
  intro v₁ v₂ h
  have hv : augVertexMatrix simplexVertMat *ᵥ (v₁ - v₂) = 0 := by
    rw [mulVec_sub, h, sub_self]
  have h0 : (v₁ - v₂) 1 = 0 := by
    simpa [simplexVertMat, augVertexMatrix, mulVec, dotProduct, Fin.sum_univ_three] using
      congrFun hv (Sum.inl 0)
  have h1 : (v₁ - v₂) 2 = 0 := by
    simpa [simplexVertMat, augVertexMatrix, mulVec, dotProduct, Fin.sum_univ_three] using
      congrFun hv (Sum.inl 1)
  have h2 : (v₁ - v₂) 0 + (v₁ - v₂) 1 + (v₁ - v₂) 2 = 0 := by
    have hs := congrFun hv (Sum.inr ())
    simp only [augVertexMatrix_apply_inr, mulVec, dotProduct, Fin.sum_univ_three, one_mul,
      Pi.zero_apply] at hs
    linarith
  rw [← sub_eq_zero]
  ext j; fin_cases j <;> simp [h0, h1] at h2 ⊢; linarith

/-- Joint intended-domain inhabitation witness on $\mathbb{R}^2$ with $\ell_1 = 3$ simplex
vertices $(0,0)^\top, (1,0)^\top, (0,1)^\top$, $i = 0$, and $f = (1, 2)^\top$: simultaneously
verifies normal-equation uniqueness, LP feasibility `(17)`, LP dual `(18)`, primal-dual slack
system `(19)`, QP `(20)` global optimality with value `0`, LICQ, and KKT `(22)`–`(25)`. -/
theorem exists_joint_lp_qp_kkt_witness_fin2_fin3 :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (f : Fin 2 → ℝ) (i : Fin 3)
      (α : Fin 3 → ℝ) (y : Fin 2 ⊕ Unit → ℝ) (s η : Fin 3 → ℝ),
      Function.Injective (augVertexMatrix X).mulVec ∧
      α = normalEqSol X f ∧
      IsPolytopeVertexTangentCoeff X f i α ∧
      IsDualFeasible18 X i y ∧
      IsPrimalDualSlack19 X f i α y s ∧
      α ∈ qpFeasible 3 i ∧
      qpObj X f α = 0 ∧
      (∀ α' ∈ qpFeasible 3 i, qpObj X f α ≤ qpObj X f α') ∧
      (qpNonlinearProgram X f i).HasLICQ (WithLp.toLp 2 α) ∧
      IsQPKKTPoint X f i α η := by
  let f : Fin 2 → ℝ := ![1, 2]
  let α : Fin 3 → ℝ := ![-3, 1, 2]
  have haug : augVertexMatrix simplexVertMat *ᵥ α = augFieldVec f := by
    ext x
    cases x with
    | inl r =>
      fin_cases r <;>
        simp [simplexVertMat, f, α, augVertexMatrix, augFieldVec, mulVec, dotProduct,
          Fin.sum_univ_three]
    | inr u =>
      simp [f, α, augVertexMatrix, augFieldVec, mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have hα_tan : IsPolytopeVertexTangentCoeff simplexVertMat f 0 α := by
    rw [isPolytopeVertexTangentCoeff_iff_aug]
    refine ⟨haug, fun j hj ↦ ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · simp [α]
    · simp [α]
  have hslack : IsPrimalDualSlack19 simplexVertMat f 0 α 0 0 :=
    ⟨haug, by simp, fun j _ ↦ by simp, hα_tan.2.2, fun _ _ ↦ le_rfl, by simp⟩
  have hqp0 : qpObj simplexVertMat f α = 0 := (qpObj_eq_zero_iff simplexVertMat f α).2 hα_tan.1
  have hkkt : IsQPKKTPoint simplexVertMat f 0 α 0 := by
    rw [isQPKKTPoint_iff]
    refine ⟨?_, hα_tan.2.1, hα_tan.2.2, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩
    ext k; simp [hα_tan.1]
  exact ⟨simplexVertMat, f, 0, α, 0, 0, 0, injective_augSimplexVertMat,
    eq_normalEqSol_of_aug_mulVec_eq injective_augSimplexVertMat haug, hα_tan,
    hslack.to_isDualFeasible18, hslack, ⟨hα_tan.2.1, hα_tan.2.2⟩, hqp0,
    fun α' _ ↦ hqp0.trans_le (qpObj_nonneg simplexVertMat f α'),
    qpNonlinearProgram_hasLICQ simplexVertMat f 0 _, hkkt⟩

/-- Infeasible direction witness on the same 2-simplex with $f = (-1, -1)^\top$: model `(17)` is
infeasible (certified both by `normalEqSol X f 1 < 0` and by the Farkas dual certificate
$y = (-1, -1, 0)^\top$), whereas model `(20)` attains its strictly positive minimum `1` at
$\alpha^* = 0$ with KKT multipliers $\eta^* = (0, 1, 1)^\top$. -/
theorem exists_infeasible_qp_kkt_witness_fin2_fin3 :
    ∃ (X : Matrix (Fin 2) (Fin 3) ℝ) (f : Fin 2 → ℝ) (i : Fin 3)
      (y : Fin 2 ⊕ Unit → ℝ) (αStar ηStar : Fin 3 → ℝ),
      (¬ ∃ α, IsPolytopeVertexTangentCoeff X f i α) ∧
      normalEqSol X f 1 < 0 ∧
      IsDualFeasible18 X i y ∧
      0 < augFieldVec f ⬝ᵥ y ∧
      αStar ∈ qpFeasible 3 i ∧
      0 < qpObj X f αStar ∧
      (∀ α' ∈ qpFeasible 3 i, qpObj X f αStar ≤ qpObj X f α') ∧
      (qpNonlinearProgram X f i).HasLICQ (WithLp.toLp 2 αStar) ∧
      IsQPKKTPoint X f i αStar ηStar := by
  let f : Fin 2 → ℝ := ![-1, -1]
  let y : Fin 2 ⊕ Unit → ℝ := Sum.elim ![-1, -1] (fun _ ↦ 0)
  let ηStar : Fin 3 → ℝ := ![0, 1, 1]
  have hy_feas : IsDualFeasible18 simplexVertMat 0 y := by
    refine ⟨?_, fun j hj ↦ ?_⟩
    · simp [simplexVertMat, y, augVertexMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j
      · exact absurd rfl hj
      · simp [simplexVertMat, y, augVertexMatrix, mulVec, dotProduct, Fin.sum_univ_two]
      · simp [simplexVertMat, y, augVertexMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  have hy_pos : 0 < augFieldVec f ⬝ᵥ y := by
    simp [f, y, augFieldVec, dotProduct, Fin.sum_univ_two]
  have hinfeas : ¬ ∃ α, IsPolytopeVertexTangentCoeff simplexVertMat f 0 α := by
    intro h
    linarith [(strong_duality_17_18_iff simplexVertMat f 0).1 h y hy_feas]
  let αCand : Fin 3 → ℝ := ![2, -1, -1]
  have hcand_aug : augVertexMatrix simplexVertMat *ᵥ αCand = augFieldVec f := by
    ext x
    cases x with
    | inl r =>
      fin_cases r <;>
        simp [simplexVertMat, f, αCand, augVertexMatrix, augFieldVec, mulVec, dotProduct,
          Fin.sum_univ_three]
    | inr u =>
      simp [f, αCand, augVertexMatrix, augFieldVec, mulVec, dotProduct, Fin.sum_univ_three]
      norm_num
  have hnorm_eq : normalEqSol simplexVertMat f = αCand :=
    (eq_normalEqSol_of_aug_mulVec_eq injective_augSimplexVertMat hcand_aug).symm
  have hkkt : IsQPKKTPoint simplexVertMat f 0 0 ηStar := by
    rw [isQPKKTPoint_iff]
    refine ⟨?_, by simp, fun _ _ ↦ le_rfl, fun j hj ↦ ?_, fun _ _ ↦ by simp⟩
    · ext k
      rw [mulVec_zero, zero_sub, mulVec_neg]
      fin_cases k <;>
        simp [simplexVertMat, f, ηStar]
    · fin_cases j
      · exact absurd rfl hj
      · simp [ηStar]
      · simp [ηStar]
  refine ⟨simplexVertMat, f, 0, y, 0, ηStar, hinfeas, by simp [hnorm_eq, αCand], hy_feas, hy_pos,
    zero_mem_qpFeasible 3 0,
    qp_optimal_pos_of_infeasible hinfeas (zero_mem_qpFeasible 3 0),
    ((isQPKKTPoint_iff_isGlobalMin simplexVertMat f 0 0).1 ⟨ηStar, hkkt⟩).2,
    qpNonlinearProgram_hasLICQ simplexVertMat f 0 0, hkkt⟩

end Witnesses

end

end Papers.arxiv_2207_05429.PolytopeOpt
