module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rogozin, Demyan Yarmoshik, Ksenia
   Kopylova, Alexander Gasnikov, "Decentralized Strongly-Convex Optimization with Affine
   Constraints: Primal and Dual Approaches", arXiv:2207.04555, https://arxiv.org/abs/2207.04555,
   DOI: https://doi.org/10.1007/978-3-031-22990-9_7. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.AffinelyConstrained.DualFastGradient
public import Papers.arxiv_2207_04555.PrimalApproach

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic

/-!
# Globally Dual Approach via Fast Dual Gradient Method and Chebyshev Acceleration

Composite Fenchel dual objective `\Phi(y) = F^*(\mathbf{A}^\top y)` incorporating both local
affine constraints `\mathbf{B}\mathbf{x} = 0` and network consensus constraints
`\mathbf{W}\mathbf{x} = 0`, dual smoothness and subspace strong convexity on
`\mathrm{range}\,\mathbf{A}`, primal recovery from dual gradient and objective bounds, the
primal-space Globally Dual Method (Algorithm 2), and Chebyshev polynomial acceleration
(`arXiv:2207.04555`, Section 5).

## Main declarations

* `Papers.arxiv_2207_04555.primalBlockOpCLM`, `Papers.arxiv_2207_04555.primalBlockAdjCLM`,
  `Papers.arxiv_2207_04555.globallyDualObj`, `Papers.arxiv_2207_04555.globallyDualGrad`,
  `Papers.arxiv_2207_04555.globallyDualPrimalMap`,
  `Papers.arxiv_2207_04555.unstackVec_globallyDualPrimalMap_eq`.
* `Papers.arxiv_2207_04555.globallyDualObj_eq_sSup`,
  `Papers.arxiv_2207_04555.globallyDual_hasLipschitzGrad`,
  `Papers.arxiv_2207_04555.globallyDual_strongConvexOn_range`,
  `Papers.arxiv_2207_04555.globallyDual_existsUnique_minimizer`,
  `Papers.arxiv_2207_04555.globallyDual_kkt_of_isMinOn_range`.
* `Papers.arxiv_2207_04555.globallyDual_primal_recovery_of_grad_le`,
  `Papers.arxiv_2207_04555.globallyDual_primal_recovery_of_obj_gap_le`,
  `Papers.arxiv_2207_04555.globallyDual_primal_recovery_counterexample`.
* `Papers.arxiv_2207_04555.globallyDualAdjointSeq`,
  `Papers.arxiv_2207_04555.globallyDualAdjointSeq_cur_eq`,
  `Papers.arxiv_2207_04555.globallyDualAdjointSeq_cur_mem_range`,
  `Papers.arxiv_2207_04555.globallyDualAdjointSeq_dual_sub_le`,
  `Papers.arxiv_2207_04555.globallyDualAdjointSeq_primal_norm_sub_sq_le`,
  `Papers.arxiv_2207_04555.globallyDual_complexity`,
  `Papers.arxiv_2207_04555.chebyshevGloballyDual_complexity`.

## Source correspondence

* `main.tex` (Section 5, Algorithm 2, lines 233–294).

## Formalization Notes

* In `main.tex:262–268`, primal recovery claims `‖∇Φ(y)‖ ≤ ε / R_y → F(x(y)) - F(x^*) ≤ ε` under
  `‖y‖ ≤ 2 * R_y`. By `F(x(y)) - F(x^*) ≤ ⟪y, ∇Φ(y)⟫ ≤ ‖y‖ * ‖∇Φ(y)‖`, `‖∇Φ(y)‖ ≤ ε / R_y`
  yields the sharp bound `2 * ε`, whereas `F(x(y)) - F(x^*) ≤ ε` can fail when `‖y‖ = 2 * R_y`
  (`globallyDual_primal_recovery_counterexample`). Tightening the threshold to `ε / (2 * R_y)`
  recovers `F(x(y)) - F(x^*) ≤ ε` (`globallyDual_primal_recovery_of_grad_le` and
  `globallyDual_primal_recovery_of_obj_gap_le`) without changing asymptotic complexity.
-/

public section

open Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2207_04555

/-! ### 1. Continuous Block Operators, Global Dual Objective, Gradient, and Primal Recovery -/

section GloballyDualDefs

/-- Continuous linear map version of `primalBlockOp B W γ`. -/
noncomputable def primalBlockOpCLM {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    StackedVec m d →L[ℝ] PrimalDualVec m p d :=
  ⟨primalBlockOp B W γ, (primalBlockOp B W γ).continuous_of_finiteDimensional⟩

/-- Continuous linear map version of `primalBlockAdj B W γ`. -/
noncomputable def primalBlockAdjCLM {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) :
    PrimalDualVec m p d →L[ℝ] StackedVec m d :=
  ⟨primalBlockAdj B W γ, (primalBlockAdj B W γ).continuous_of_finiteDimensional⟩

@[simp] theorem primalBlockOpCLM_apply {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (x : StackedVec m d) :
    primalBlockOpCLM B W γ x = primalBlockOp B W γ x := by rfl

@[simp] theorem primalBlockAdjCLM_apply {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : PrimalDualVec m p d) :
    primalBlockAdjCLM B W γ y = primalBlockAdj B W γ y := by rfl

private lemma inner_primalBlockOpCLM_adj {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (x : StackedVec m d)
    (y : PrimalDualVec m p d) :
    ⟪primalBlockOpCLM B W γ x, y⟫_ℝ = ⟪x, primalBlockAdjCLM B W γ y⟫_ℝ :=
  inner_primalBlockOp_eq_inner_primalBlockAdj B W γ x y

private lemma norm_primalBlockOpCLM_sq_le {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ) (x : StackedVec m d) :
    ‖primalBlockOpCLM B W γ x‖ ^ 2 ≤
      symmMaxEig (primalBlockGram B W γ) (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) *
        ‖x‖ ^ 2 :=
  norm_primalBlockOp_sq_le B hW γ x

private lemma le_norm_primalBlockAdjCLM_sq_of_mem_range {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ) {y : PrimalDualVec m p d}
    (hy : y ∈ LinearMap.range (primalBlockOpCLM B W γ).toLinearMap) :
    symmMinPosEig (primalBlockGram B W γ)
        (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) * ‖y‖ ^ 2 ≤
      ‖primalBlockAdjCLM B W γ y‖ ^ 2 :=
  le_norm_primalBlockAdj_sq_of_mem_range B hW γ hy

private lemma liftedObj_smooth_and_convex {m d : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) :
    0 < μ ∧ μ ≤ L ∧ StrongConvexOn Set.univ μ (liftedObj f) ∧
      TauCeti.HasLipschitzGrad L (liftedObj f) (liftedGrad g) := by
  obtain ⟨hμ, hμL, hfl⟩ := hobj
  exact ⟨hμ, hμL, liftedObj_strongConvexOn fun i ↦ (hfl i).1,
    liftedObj_hasLipschitzGrad (hμ.trans_le hμL).le fun i ↦ (hfl i).2⟩

/-- Global Fenchel dual objective `\Phi(y) = F^*(\mathbf{A}^\top y)` (`main.tex:239`). -/
noncomputable def globallyDualObj {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (y : PrimalDualVec m p d) : ℝ :=
  Optimization.compositeDualObj (liftedObj f) (primalBlockAdjCLM B W γ) y

theorem globallyDualObj_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (y : PrimalDualVec m p d) :
    globallyDualObj f B W γ y =
      Optimization.compositeDualObj (liftedObj f) (primalBlockAdjCLM B W γ) y := by rfl

/-- Global dual gradient `\nabla\Phi(y) = \mathbf{A}\nabla F^*(\mathbf{A}^\top y)`
(`main.tex:241`). -/
noncomputable def globallyDualGrad {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (y : PrimalDualVec m p d) : PrimalDualVec m p d :=
  Optimization.compositeDualGrad (liftedObj f) (primalBlockOpCLM B W γ)
    (primalBlockAdjCLM B W γ) y

theorem globallyDualGrad_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (y : PrimalDualVec m p d) :
    globallyDualGrad f B W γ y =
      Optimization.compositeDualGrad (liftedObj f) (primalBlockOpCLM B W γ)
        (primalBlockAdjCLM B W γ) y := by rfl

/-- Primal recovery map `x(y) = \nabla F^*(\mathbf{A}^\top y)` (`main.tex:241, 269`). -/
noncomputable def globallyDualPrimalMap {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (y : PrimalDualVec m p d) : StackedVec m d :=
  Optimization.dualPrimalMap (liftedObj f) (primalBlockAdjCLM B W γ y)

theorem globallyDualPrimalMap_def {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (y : PrimalDualVec m p d) :
    globallyDualPrimalMap f B W γ y =
      Optimization.dualPrimalMap (liftedObj f) (primalBlockAdjCLM B W γ y) := by rfl

/-- Dual gradient identity `\nabla\Phi(y) = \mathbf{A} x(y)` (`main.tex:241`). -/
theorem globallyDualGrad_eq_primalBlockOp_primalMap {m p d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : PrimalDualVec m p d) :
    globallyDualGrad f B W γ y = primalBlockOp B W γ (globallyDualPrimalMap f B W γ y) := by rfl

/-- Nodewise local decomposition of primal recovery (`main.tex:241`):
`(x(y))_i = \nabla f_i^*((\mathbf{A}^\top y)_i)` is computed locally at node `i`. -/
theorem unstackVec_globallyDualPrimalMap_eq {m p d : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ) (y : PrimalDualVec m p d) (i : Fin m) :
    unstackVec (globallyDualPrimalMap f B W γ y) i =
      Optimization.dualPrimalMap (f i) (unstackVec (primalBlockAdj B W γ y) i) := by
  obtain ⟨hμ, _, hFconv, hFsmooth⟩ := liftedObj_smooth_and_convex hobj
  have hfl := hobj.2.2
  have hgrad := Optimization.grad_dualPrimalMap hμ hFconv hFsmooth (primalBlockAdjCLM B W γ y)
  have hi : g i (unstackVec (globallyDualPrimalMap f B W γ y) i) =
      unstackVec (primalBlockAdj B W γ y) i := by
    simpa only [liftedGrad_def, unstackVec_stackVec, globallyDualPrimalMap_def,
      primalBlockAdjCLM_apply] using congrArg (fun z ↦ unstackVec z i) hgrad
  rw [← hi, Optimization.dualPrimalMap_grad hμ (hfl i).1 (hfl i).2]

end GloballyDualDefs

/-! ### 2. Global Dual Regularity and Unique Dual Minimizer -/

section GloballyDualRegularity

private lemma symmMaxEig_primalBlockGram_nonneg {m p d : ℕ} (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ) :
    0 ≤ symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) := by
  by_cases hne : Nonempty (Fin m × Fin d)
  · have _ : Nonempty (Fin m × Fin d) := hne
    rw [symmMaxEig_of_nonempty]
    have hH := isHermitian_iff_isSymm.mpr (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm)
    exact (hH.posSemidef_iff_minEigenvalue_nonneg.mp
      (primalBlockGram_posSemidef B W γ hW)).trans hH.minEigenvalue_le_maxEigenvalue
  · have _ : IsEmpty (Fin m × Fin d) := not_nonempty_iff.mp hne
    rw [symmMaxEig_of_isEmpty]

/-- **Saddle variational representation (`main.tex:239`)**:
`\Phi(y) = \sup_{\mathbf{x}} \{-F(\mathbf{x}) + \langle y, \mathbf{A}\mathbf{x}\rangle\}`. -/
theorem globallyDualObj_eq_sSup {m p d : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (y : PrimalDualVec m p d) :
    globallyDualObj f B W γ y =
      sSup (Set.range fun x : StackedVec m d ↦ -liftedObj f x + ⟪y, primalBlockOp B W γ x⟫_ℝ) :=
  Optimization.compositeDualObj_eq_sSup (liftedObj f) (inner_primalBlockOpCLM_adj B W γ) y

/-- **Global dual smoothness (`main.tex:241`)**: for
`LA \ge \lambda_{\max}(\mathbf{A}^\top\mathbf{A})`, `\Phi` has `(LA / \mu)`-Lipschitz gradient
`\nabla\Phi` on the entire dual space. -/
theorem globallyDual_hasLipschitzGrad {m p d : ℕ} {μ L LA : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hLA_ge : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) ≤ LA) :
    TauCeti.HasLipschitzGrad (LA / μ) (globallyDualObj f B W γ) (globallyDualGrad f B W γ) := by
  obtain ⟨hμ, _, hFconv, hFsmooth⟩ := liftedObj_smooth_and_convex hobj
  have hLA0 : 0 ≤ LA := (symmMaxEig_primalBlockGram_nonneg B hW γ).trans hLA_ge
  exact Optimization.hasLipschitzGrad_compositeDualObj hμ hLA0 hFconv hFsmooth
    (inner_primalBlockOpCLM_adj B W γ)
    (fun x ↦ (norm_primalBlockOpCLM_sq_le B hW γ x).trans
      (mul_le_mul_of_nonneg_right hLA_ge (sq_nonneg _)))

/-- **Subspace strong convexity (`main.tex:241`)**: for
`\mu_A \le \lambda_{\min}^+(\mathbf{A}^\top\mathbf{A})`, `\Phi` is `(\mu_A / L)`-strongly convex on
`\mathrm{range}\,\mathbf{A} = (\ker\mathbf{A}^\top)^\perp`. -/
theorem globallyDual_strongConvexOn_range {m p d : ℕ} {μ L μA : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hμA_le : μA ≤ symmMinPosEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm)) :
    StrongConvexOn (LinearMap.range (primalBlockOp B W γ) : Set (PrimalDualVec m p d))
      (μA / L) (globallyDualObj f B W γ) := by
  obtain ⟨hμ, hμL, hFconv, hFsmooth⟩ := liftedObj_smooth_and_convex hobj
  exact Optimization.strongConvexOn_compositeDualObj hμ hμL hFconv hFsmooth
    (fun y hy ↦ (mul_le_mul_of_nonneg_right hμA_le (sq_nonneg _)).trans
      (le_norm_primalBlockAdjCLM_sq_of_mem_range B hW γ hy))

/-- **Existence and uniqueness of dual minimizer (`main.tex:242-244`)**: when
`0 < \mu_A \le \lambda_{\min}^+(\mathbf{A}^\top\mathbf{A})`, `\Phi` admits a unique minimizer
`y^* \in \mathrm{range}\,\mathbf{A}`. -/
theorem globallyDual_existsUnique_minimizer {m p d : ℕ} {μ L μA : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hμA_pos : 0 < μA)
    (hμA_le : μA ≤ symmMinPosEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm)) :
    ∃! yStar : PrimalDualVec m p d,
      yStar ∈ LinearMap.range (primalBlockOp B W γ) ∧
        IsMinOn (globallyDualObj f B W γ)
          (LinearMap.range (primalBlockOp B W γ) : Set (PrimalDualVec m p d)) yStar := by
  obtain ⟨hμ, hμL, hFconv, hFsmooth⟩ := liftedObj_smooth_and_convex hobj
  have hμALA : μA ≤ symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) := hμA_le.trans
    (symmMinPosEig_le_symmMaxEig (primalBlockGram_posSemidef B W γ hW))
  exact Optimization.existsUnique_isMinOn_compositeDualObj hμ hμL hμA_pos hμALA hFconv hFsmooth
    (inner_primalBlockOpCLM_adj B W γ) (norm_primalBlockOpCLM_sq_le B hW γ)
    (LinearMap.range (primalBlockOp B W γ)).isClosed_of_finiteDimensional
    (fun y hy ↦ (mul_le_mul_of_nonneg_right hμA_le (sq_nonneg _)).trans
      (le_norm_primalBlockAdjCLM_sq_of_mem_range B hW γ hy))

/-- Any dual minimizer `y^* \in \mathrm{range}\,\mathbf{A}` satisfies `\nabla\Phi(y^*) = 0`,
globally minimizes `\Phi` on `Set.univ`, and recovers the unique optimal feasible primal point
`x^* = \nabla F^*(\mathbf{A}^\top y^*)`. -/
theorem globallyDual_kkt_of_isMinOn_range {m p d : ℕ} {μ L : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    {yStar : PrimalDualVec m p d}
    (hyStar : yStar ∈ LinearMap.range (primalBlockOp B W γ))
    (hmin : IsMinOn (globallyDualObj f B W γ)
      (LinearMap.range (primalBlockOp B W γ) : Set (PrimalDualVec m p d)) yStar) :
    globallyDualGrad f B W γ yStar = 0 ∧
      IsMinOn (globallyDualObj f B W γ) Set.univ yStar ∧
      let xStar := globallyDualPrimalMap f B W γ yStar
      primalBlockOp B W γ xStar = 0 ∧
        IsMinOn (liftedObj f)
          {x : StackedVec m d | primalBlockOp B W γ x = 0} xStar := by
  obtain ⟨hμ, hμL, hFconv, hFsmooth⟩ := liftedObj_smooth_and_convex hobj
  have hLA0 := symmMaxEig_primalBlockGram_nonneg B hW γ
  have hadj := inner_primalBlockOpCLM_adj B W γ
  have hgrad0 : globallyDualGrad f B W γ yStar = 0 :=
    Optimization.compositeDualGrad_eq_zero_of_isMinOn hμ hLA0 hFconv hFsmooth hadj
      (norm_primalBlockOpCLM_sq_le B hW γ) le_rfl hyStar hmin
  have huniv : IsMinOn (globallyDualObj f B W γ) Set.univ yStar :=
    Optimization.isMinOn_univ_compositeDualObj hμ hμL hLA0 hFconv hFsmooth hadj
      (norm_primalBlockOpCLM_sq_le B hW γ) hgrad0
  obtain ⟨hAx, _, _, hxmin, _, _⟩ :=
    Optimization.primal_kkt_of_compositeDualGrad_zero hμ hFconv hFsmooth hadj hgrad0
  exact ⟨hgrad0, huniv, hAx, hxmin⟩

end GloballyDualRegularity

/-! ### 3. Primal Recovery and Dual-to-Primal Accuracy Translation -/

section PrimalRecovery

/-- **Primal recovery from dual gradient bounds (`main.tex:259-269`)**:
when `‖y‖ \le 2 R_y`, `‖\nabla\Phi(y)‖ \le \varepsilon / (2 R_y)`, and
`‖\nabla\Phi(y)‖ \le \varepsilon`, the recovered point `x(y) = \nabla F^*(\mathbf{A}^\top y)`
satisfies `F(x(y)) - F(x^*) \le \varepsilon` and `‖\mathbf{A} x(y)‖ \le \varepsilon`. -/
theorem globallyDual_primal_recovery_of_grad_le {m p d : ℕ} {μ L Ry ε : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    {yStar y : PrimalDualVec m p d}
    (hgrad0 : globallyDualGrad f B W γ yStar = 0)
    (hRy : 0 < Ry) (hy : ‖y‖ ≤ 2 * Ry)
    (hg_div : ‖globallyDualGrad f B W γ y‖ ≤ ε / (2 * Ry))
    (hg_eps : ‖globallyDualGrad f B W γ y‖ ≤ ε) :
    let xStar := globallyDualPrimalMap f B W γ yStar
    liftedObj f (globallyDualPrimalMap f B W γ y) - liftedObj f xStar ≤ ε ∧
      ‖primalBlockOp B W γ (globallyDualPrimalMap f B W γ y)‖ ≤ ε := by
  obtain ⟨hμ, _, hFconv, hFsmooth⟩ := liftedObj_smooth_and_convex hobj
  exact ⟨Optimization.sub_primal_le_of_norm_compositeDualGrad_le_div_two hμ hFconv hFsmooth
      (inner_primalBlockOpCLM_adj B W γ) hgrad0 hRy hy hg_div,
    Optimization.norm_apply_dualPrimalMap_le hg_eps⟩

private lemma norm_grad_le_of_obj_gap_le {m p d : ℕ} {μ L LA εΦ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hLA_ge : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) ≤ LA)
    {yStar y : PrimalDualVec m p d}
    (hyStar : yStar ∈ LinearMap.range (primalBlockOp B W γ))
    (hmin : IsMinOn (globallyDualObj f B W γ)
      (LinearMap.range (primalBlockOp B W γ) : Set (PrimalDualVec m p d)) yStar)
    (hgap : globallyDualObj f B W γ y - globallyDualObj f B W γ yStar ≤ εΦ) :
    ‖globallyDualGrad f B W γ y‖ ≤ Real.sqrt (2 * (LA / μ) * εΦ) := by
  obtain ⟨_, huniv, _⟩ := globallyDual_kkt_of_isMinOn_range hobj B hW γ hyStar hmin
  obtain ⟨hμ, _, hFconv, hFsmooth⟩ := liftedObj_smooth_and_convex hobj
  have hLA0 : 0 ≤ LA := (symmMaxEig_primalBlockGram_nonneg B hW γ).trans hLA_ge
  have hsq := Optimization.norm_compositeDualGrad_sq_le_two_mul_sub hμ hLA0 hFconv hFsmooth
    (inner_primalBlockOpCLM_adj B W γ)
    (fun x ↦ (norm_primalBlockOpCLM_sq_le B hW γ x).trans
      (mul_le_mul_of_nonneg_right hLA_ge (sq_nonneg _)))
    huniv y
  exact Real.le_sqrt_of_sq_le (hsq.trans (mul_le_mul_of_nonneg_left hgap (by positivity)))

/-- **Dual-to-primal accuracy translation (`main.tex:271-272`)**:
for `‖y‖ \le 2 R_y`, a dual objective gap
`\Phi(y) - \Phi(y^*) \le \varepsilon^2 / (2 (LA / \mu) \max\{1, 4 R_y^2\})`
yields `F(x(y)) - F(x^*) \le \varepsilon` and `‖\mathbf{A} x(y)‖ \le \varepsilon`. -/
theorem globallyDual_primal_recovery_of_obj_gap_le {m p d : ℕ} {μ L LA Ry ε : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hLA_pos : 0 < LA)
    (hLA_ge : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) ≤ LA)
    {yStar y : PrimalDualVec m p d}
    (hyStar : yStar ∈ LinearMap.range (primalBlockOp B W γ))
    (hmin : IsMinOn (globallyDualObj f B W γ)
      (LinearMap.range (primalBlockOp B W γ) : Set (PrimalDualVec m p d)) yStar)
    (hRy : 0 < Ry) (hy : ‖y‖ ≤ 2 * Ry) (hε : 0 < ε)
    (hgap : globallyDualObj f B W γ y - globallyDualObj f B W γ yStar ≤
      ε ^ 2 / (2 * (LA / μ) * max 1 (4 * Ry ^ 2))) :
    let xStar := globallyDualPrimalMap f B W γ yStar
    liftedObj f (globallyDualPrimalMap f B W γ y) - liftedObj f xStar ≤ ε ∧
      ‖primalBlockOp B W γ (globallyDualPrimalMap f B W γ y)‖ ≤ ε := by
  obtain ⟨hgrad0, _⟩ := globallyDual_kkt_of_isMinOn_range hobj B hW γ hyStar hmin
  have hμ : 0 < μ := hobj.1
  set M := max 1 (4 * Ry ^ 2)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hκ_pos : 0 < 2 * (LA / μ) := by positivity
  have hgrad_le := norm_grad_le_of_obj_gap_le hobj B hW γ hLA_ge hyStar hmin hgap
  have hprod_eq : 2 * (LA / μ) * (ε ^ 2 / (2 * (LA / μ) * M)) = ε ^ 2 / M := by
    field_simp [hκ_pos.ne', hM_pos.ne']
  have hg_div : ‖globallyDualGrad f B W γ y‖ ≤ ε / (2 * Ry) := by
    refine hgrad_le.trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    rw [hprod_eq, div_pow, div_le_div_iff₀ hM_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((by ring : (2 * Ry) ^ 2 = 4 * Ry ^ 2).le.trans (le_max_right _ _)) (sq_nonneg ε)
  have hg_eps : ‖globallyDualGrad f B W γ y‖ ≤ ε := by
    refine hgrad_le.trans (Real.sqrt_le_iff.2 ⟨hε.le, ?_⟩)
    rw [hprod_eq]; exact div_le_self (sq_nonneg ε) (le_max_left _ _)
  exact globallyDual_primal_recovery_of_grad_le hobj B W γ hgrad0 hRy hy hg_div hg_eps

/-- **Source Discrepancy Counterexample (Section 5, `main.tex:262–268`)**: under
`‖y*‖ ≤ R_y`, `‖y - y*‖ ≤ R_y`, `‖y‖ ≤ 2 * R_y`, and `‖∇Φ(y)‖ ≤ ε / R_y`,
`F(x(y)) - F(x^*) ≤ ε` can fail (`3 / 2 > 1` on `m = 4, p = 1, d = 2, γ = 1, R_y = 1, ε = 1`),
showing why `globallyDual_primal_recovery_of_grad_le` tightens the gradient threshold to
`ε / (2 * R_y)`. -/
theorem globallyDual_primal_recovery_counterexample :
    let d₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), 0]
    let f : Fin 4 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ u ↦ (1 / 2 : ℝ) * ‖u - d₀‖ ^ 2
    let g : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ u ↦ u - d₀
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let W : Matrix (Fin 4) (Fin 4) ℝ :=
      let _ := Classical.decRel (⊤ : SimpleGraph (Fin 4)).Adj
      (⊤ : SimpleGraph (Fin 4)).lapMatrix ℝ
    let yStar : PrimalDualVec 4 1 2 :=
      mkPrimalDualVec (stackVec fun _ : Fin 4 ↦ WithLp.toLp 2 ![(1 / 2 : ℝ)]) 0
    let y : PrimalDualVec 4 1 2 :=
      mkPrimalDualVec (stackVec fun _ : Fin 4 ↦ WithLp.toLp 2 ![(1 : ℝ)]) 0
    IsSmoothStronglyConvexObj 1 1 f g ∧
      IsMixingMatrix (⊤ : SimpleGraph (Fin 4)) W ∧
      yStar ∈ LinearMap.range (primalBlockOp B W 1) ∧
      y ∈ LinearMap.range (primalBlockOp B W 1) ∧
      globallyDualGrad f B W 1 yStar = 0 ∧
      ‖yStar‖ ≤ (1 : ℝ) ∧
      ‖y - yStar‖ ≤ (1 : ℝ) ∧
      ‖y‖ ≤ 2 * (1 : ℝ) ∧
      ‖globallyDualGrad f B W 1 y‖ ≤ (1 : ℝ) / (1 : ℝ) ∧
      ‖globallyDualGrad f B W 1 y‖ ≤ (1 : ℝ) ∧
      ¬ (liftedObj f (globallyDualPrimalMap f B W 1 y) -
          liftedObj f (globallyDualPrimalMap f B W 1 yStar) ≤ (1 : ℝ)) := by
  intro d₀ f g B W yStar y
  have hf_conv : ∀ i : Fin 4, StrongConvexOn Set.univ (1 : ℝ) (f i) := by
    intro i
    rw [strongConvexOn_iff_convex]
    have hsub : (fun u : EuclideanSpace ℝ (Fin 2) ↦ f i u - 1 / 2 * ‖u‖ ^ 2) =
        fun u ↦ -⟪d₀, u⟫_ℝ + (1 / 2 : ℝ) * ‖d₀‖ ^ 2 := by
      ext u; dsimp only [f]; rw [norm_sub_sq_real, real_inner_comm]; ring
    rw [hsub]
    convert (LinearMap.convexOn (-innerSL ℝ d₀).toLinearMap convex_univ).add_const
      ((1 / 2 : ℝ) * ‖d₀‖ ^ 2) using 1
    ext u; simp
  have hf_smooth : ∀ i : Fin 4, TauCeti.HasLipschitzGrad (1 : ℝ) (f i) (g i) := by
    intro i; refine ⟨zero_le_one, fun u ↦ ?_, fun _ _ ↦ by simp [g]⟩
    convert (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (u - d₀)).comp u
      ((hasFDerivAt_id u).sub_const d₀) using 1
    · ext w; simp only [Function.comp_apply, id_eq, f]; ring
    · simp [g]
  have hobj : IsSmoothStronglyConvexObj 1 1 f g :=
    ⟨zero_lt_one, le_rfl, fun i ↦ ⟨hf_conv i, hf_smooth i⟩⟩
  have hconn : (⊤ : SimpleGraph (Fin 4)).Connected :=
    ⟨fun u v ↦ by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl u
      · exact SimpleGraph.Adj.reachable huv⟩
  have hW : IsMixingMatrix (⊤ : SimpleGraph (Fin 4)) W := by
    simpa only [W] using lapMatrix_isMixingMatrix hconn
  have hFconv : StrongConvexOn Set.univ (1 : ℝ) (liftedObj f) :=
    liftedObj_strongConvexOn (fun i ↦ hf_conv i)
  have hFsmooth : TauCeti.HasLipschitzGrad (1 : ℝ) (liftedObj f) (liftedGrad g) :=
    liftedObj_hasLipschitzGrad zero_le_one (fun i ↦ hf_smooth i)
  have hT : (constraintMatrix 4 B)ᵀ = constraintMatrix 4 Bᵀ := by
    rw [constraintMatrix_def, ← kroneckerMap_transpose, transpose_one, constraintMatrix_def]
  have hxStar_grad : primalBlockAdj B W 1 yStar = liftedGrad g 0 := by
    rw [← stackVec_unstackVec (primalBlockAdj B W 1 yStar), ← stackVec_unstackVec (liftedGrad g 0)]
    congr 1; funext i
    rw [primalBlockAdj_apply,
      show yStar.ofLp.1 = stackVec fun _ : Fin 4 ↦ WithLp.toLp 2 ![(1 / 2 : ℝ)] from rfl,
      show yStar.ofLp.2 = 0 from rfl, map_zero, smul_zero, add_zero, hT,
      unstackVec_constraintMatrix_toEuclideanLin, unstackVec_stackVec, liftedGrad_def,
      unstackVec_stackVec, unstackVec_zero]
    ext j; fin_cases j <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin, B, d₀, g]
  have hxStar_map : globallyDualPrimalMap f B W 1 yStar = 0 := by
    dsimp only [globallyDualPrimalMap]
    change Optimization.dualPrimalMap (liftedObj f) (primalBlockAdj B W 1 yStar) = 0
    rw [hxStar_grad]
    exact Optimization.dualPrimalMap_grad zero_lt_one hFconv hFsmooth 0
  have hgrad0 : globallyDualGrad f B W 1 yStar = 0 := by
    rw [globallyDualGrad_eq_primalBlockOp_primalMap, hxStar_map, map_zero]
  let xY : StackedVec 4 2 := stackVec fun _ : Fin 4 ↦ WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
  have hWxY : (commMatrix W 2).toEuclideanLin xY = 0 := by
    rw [commMatrix_toEuclideanLin_eq_zero_iff hW]
    intro i j; simp [xY]
  have hBxY : ∀ i : Fin 4, unstackVec ((constraintMatrix 4 B).toEuclideanLin xY) i =
      WithLp.toLp 2 ![(1 / 2 : ℝ)] := by
    intro i; rw [unstackVec_constraintMatrix_toEuclideanLin, unstackVec_stackVec]
    ext j; fin_cases j
    change ∑ k : Fin 2, B 0 k * ![1 / 2, 0] k = (1 / 2 : ℝ)
    rw [Fin.sum_univ_two]; norm_num [B]
  have hyStar_range : yStar ∈ LinearMap.range (primalBlockOp B W 1) := by
    refine ⟨xY, ?_⟩
    rw [primalBlockOp_apply, one_smul, hWxY]
    congr 1
    rw [← stackVec_unstackVec ((constraintMatrix 4 B).toEuclideanLin xY)]
    congr 1; funext i; exact hBxY i
  have hy_range : y ∈ LinearMap.range (primalBlockOp B W 1) := by
    let x1 : StackedVec 4 2 := stackVec fun _ : Fin 4 ↦ WithLp.toLp 2 ![(1 : ℝ), 0]
    refine ⟨x1, ?_⟩
    have hWx1 : (commMatrix W 2).toEuclideanLin x1 = 0 := by
      rw [commMatrix_toEuclideanLin_eq_zero_iff hW]; intro i j; simp [x1]
    rw [primalBlockOp_apply, one_smul, hWx1]
    congr 1
    rw [← stackVec_unstackVec ((constraintMatrix 4 B).toEuclideanLin x1)]
    congr 1; funext i
    rw [unstackVec_constraintMatrix_toEuclideanLin, unstackVec_stackVec]
    ext j; fin_cases j
    change ∑ k : Fin 2, B 0 k * ![1, 0] k = (1 : ℝ)
    rw [Fin.sum_univ_two]; norm_num [B]
  have hxY_grad : primalBlockAdj B W 1 y = liftedGrad g xY := by
    rw [← stackVec_unstackVec (primalBlockAdj B W 1 y), ← stackVec_unstackVec (liftedGrad g xY)]
    congr 1; funext i
    rw [primalBlockAdj_apply,
      show y.ofLp.1 = stackVec fun _ : Fin 4 ↦ WithLp.toLp 2 ![(1 : ℝ)] from rfl,
      show y.ofLp.2 = 0 from rfl, map_zero, smul_zero, add_zero, hT,
      unstackVec_constraintMatrix_toEuclideanLin, unstackVec_stackVec, liftedGrad_def,
      unstackVec_stackVec]
    ext j; fin_cases j <;> simp [Matrix.toEuclideanLin, Matrix.toLpLin, B, d₀, g, xY]; norm_num
  have hxY_map : globallyDualPrimalMap f B W 1 y = xY := by
    dsimp only [globallyDualPrimalMap]
    change Optimization.dualPrimalMap (liftedObj f) (primalBlockAdj B W 1 y) = xY
    rw [hxY_grad]
    exact Optimization.dualPrimalMap_grad zero_lt_one hFconv hFsmooth xY
  have hnorm_yStar : ‖yStar‖ ≤ (1 : ℝ) := by
    have hsq : ‖yStar‖ ^ 2 = 1 := by
      dsimp only [yStar]
      rw [norm_mkPrimalDualVec_sq, norm_sq_eq_sum_unstackVec]
      simp only [unstackVec_stackVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Fin.default_eq_zero,
        Fin.isValue, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg yStar]
  have hnorm_sub : ‖y - yStar‖ ≤ (1 : ℝ) := by
    have hsq : ‖y - yStar‖ ^ 2 = 1 := by
      have hsub : y - yStar = yStar := by
        rw [← mkPrimalDualVec_primalDualU_primalDualV (y - yStar),
          ← mkPrimalDualVec_primalDualU_primalDualV yStar]
        congr 1
        · dsimp only [y, yStar]
          simp only [primalDualU_sub, primalDualU_mkPrimalDualVec]
          rw [← stackVec_unstackVec (stackVec (fun _ : Fin 4 ↦ WithLp.toLp 2 ![(1 : ℝ)]) -
            stackVec (fun _ : Fin 4 ↦ WithLp.toLp 2 ![(1 / 2 : ℝ)]))]
          congr 1; funext i; rw [unstackVec_sub, unstackVec_stackVec, unstackVec_stackVec]
          ext j; fin_cases j; simp only [PiLp.sub_apply]; norm_num
        · dsimp only [y, yStar]; simp only [primalDualV_sub, primalDualV_mkPrimalDualVec, sub_zero]
      rw [hsub]
      dsimp only [yStar]
      rw [norm_mkPrimalDualVec_sq, norm_sq_eq_sum_unstackVec]
      simp only [unstackVec_stackVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Fin.default_eq_zero,
        Fin.isValue, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg (y - yStar)]
  have hnorm_y : ‖y‖ ≤ 2 * (1 : ℝ) := by
    have hsq : ‖y‖ ^ 2 = 4 := by
      dsimp only [y]
      rw [norm_mkPrimalDualVec_sq, norm_sq_eq_sum_unstackVec]
      simp only [unstackVec_stackVec, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Fin.default_eq_zero,
        Fin.isValue, Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg y]
  have hnorm_grad : ‖globallyDualGrad f B W 1 y‖ = 1 := by
    rw [globallyDualGrad_eq_primalBlockOp_primalMap, hxY_map, primalBlockOp_apply, one_smul, hWxY]
    have hsq : ‖mkPrimalDualVec ((constraintMatrix 4 B).toEuclideanLin xY)
        (0 : StackedVec 4 2)‖ ^ 2 = 1 := by
      rw [norm_mkPrimalDualVec_sq, norm_sq_eq_sum_unstackVec]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        hBxY, EuclideanSpace.norm_sq_eq, Fintype.sum_unique, Fin.default_eq_zero, Fin.isValue,
        Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
      norm_num
    nlinarith [norm_nonneg (mkPrimalDualVec ((constraintMatrix 4 B).toEuclideanLin xY)
      (0 : StackedVec 4 2))]
  have hobj_gap : liftedObj f (globallyDualPrimalMap f B W 1 y) -
      liftedObj f (globallyDualPrimalMap f B W 1 yStar) = 3 / 2 := by
    rw [hxY_map, hxStar_map]
    have h1 : liftedObj f xY = 2 := by
      simp only [liftedObj_def, f, xY, unstackVec_stackVec, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_four, d₀, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
      norm_num
    have h2 : liftedObj f 0 = 1 / 2 := by
      simp only [liftedObj_def, f, unstackVec_zero, zero_sub,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four, d₀, Real.norm_eq_abs,
        sq_abs]
      norm_num
    linarith
  refine ⟨hobj, hW, hyStar_range, hy_range, hgrad0, hnorm_yStar, hnorm_sub, hnorm_y, ?_, ?_, ?_⟩
  · rw [hnorm_grad]; norm_num
  · rw [hnorm_grad]
  · linarith

end PrimalRecovery

/-! ### 4. Globally Dual Method (Algorithm 2) and Iteration/Communication Complexity -/

section GloballyDualAlgorithm

private lemma gram_posSemidef {m n : Type*} [Fintype m] [Finite n] (M : Matrix m n ℝ) :
    (Mᵀ * M).PosSemidef := by
  cases nonempty_fintype n
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_gram M, fun x ↦ ?_⟩
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

private lemma gram_ne_zero_of_ne_zero {m n : Type*} [Fintype m] {M : Matrix m n ℝ} (hM : M ≠ 0) :
    Mᵀ * M ≠ 0 := by
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hM (Matrix.ext fun i j ↦ hall i j)
  intro h0
  have hdiag : (Mᵀ * M) j₀ j₀ = ∑ i : m, M i j₀ ^ 2 := by
    simp only [Matrix.mul_apply, transpose_apply, sq]
  have hpos : 0 < ∑ i : m, M i j₀ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hij)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (M i j₀)) (Finset.mem_univ i₀))
  have hzero : (Mᵀ * M) j₀ j₀ = 0 := by rw [h0, Matrix.zero_apply]
  linarith

private lemma exists_vec_ne_zero_of_matrix_ne_zero {m n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix m n ℝ} (hM : M ≠ 0) :
    ∃ v : EuclideanSpace ℝ n, M.toEuclideanLin v ≠ 0 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hM (Matrix.ext fun i j ↦ hall i j)
  refine ⟨WithLp.toLp 2 (Pi.single j 1), fun h0 ↦ hij ?_⟩
  have hi := congrFun (congrArg WithLp.ofLp h0) i
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin, mulVec_single_one] using hi

/-- Primal-space **Globally Dual Method** iterate sequence (Algorithm 2,
`main.tex:276–287`) under `p = \mathbf{A}^\top y`, instantiating `Optimization.adjointDualIter`
with `M_\Phi = 2(LA / \mu)`, `\mu_\Phi = \mu_A / L`, `q = \sqrt{\mu_\Phi / M_\Phi}`,
`\beta = (1 - q) / (1 + q)`, and `\eta = 1 / M_\Phi`. -/
noncomputable def globallyDualAdjointSeq {m p d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (γ μ L μA LA : ℝ) (p0 : StackedVec m d) :
    ℕ → Optimization.DualFGMState (StackedVec m d) :=
  let MΦ := 2 * (LA / μ)
  let μΦ := μA / L
  let q := Real.sqrt (μΦ / MΦ)
  let β := (1 - q) / (1 + q)
  let η := 1 / MΦ
  Optimization.adjointDualIter η β (liftedObj f)
    ((primalBlockAdjCLM B W γ).toLinearMap.comp (primalBlockOpCLM B W γ).toLinearMap) p0

theorem globallyDualAdjointSeq_def {m p d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (γ μ L μA LA : ℝ) (p0 : StackedVec m d) :
    globallyDualAdjointSeq f B W γ μ L μA LA p0 =
      let MΦ := 2 * (LA / μ)
      let μΦ := μA / L
      let q := Real.sqrt (μΦ / MΦ)
      Optimization.adjointDualIter (1 / MΦ) ((1 - q) / (1 + q)) (liftedObj f)
        ((primalBlockAdjCLM B W γ).toLinearMap.comp (primalBlockOpCLM B W γ).toLinearMap) p0 := by
  rfl

/-- **Exact intertwining (`main.tex:274-275`)**: initialized at `p^0 = \mathbf{A}^\top y^0`,
`(globallyDualAdjointSeq ... k).cur = \mathbf{A}^\top y^k`. -/
theorem globallyDualAdjointSeq_cur_eq {m p d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (γ μ L μA LA : ℝ) (y0 : PrimalDualVec m p d) (k : ℕ) :
    let MΦ := 2 * (LA / μ)
    let μΦ := μA / L
    let q := Real.sqrt (μΦ / MΦ)
    let β := (1 - q) / (1 + q)
    let η := 1 / MΦ
    (globallyDualAdjointSeq f B W γ μ L μA LA (primalBlockAdj B W γ y0) k).cur =
      primalBlockAdj B W γ
        (Optimization.dualFGMIter η β (globallyDualGrad f B W γ) y0 k).cur :=
  Optimization.adjointDualIter_cur_eq _ _ (liftedObj f)
    (primalBlockOpCLM B W γ) (primalBlockAdjCLM B W γ) y0 k

/-- Range invariance `p^0 \in \mathrm{range}\,\mathbf{A}^\top \Rightarrow`
`p^k \in \mathrm{range}\,\mathbf{A}^\top` (`main.tex:280`). -/
theorem globallyDualAdjointSeq_cur_mem_range {m p d : ℕ}
    (f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Matrix (Fin p) (Fin d) ℝ) (W : Matrix (Fin m) (Fin m) ℝ)
    (γ μ L μA LA : ℝ) {p0 : StackedVec m d}
    (hp0 : p0 ∈ LinearMap.range (primalBlockAdj B W γ)) (k : ℕ) :
    (globallyDualAdjointSeq f B W γ μ L μA LA p0 k).cur ∈
      LinearMap.range (primalBlockAdj B W γ) :=
  Optimization.adjointDualIter_cur_mem_range _ _ (liftedObj f)
    (primalBlockOpCLM B W γ) (primalBlockAdjCLM B W γ) hp0 k

private lemma globallyDualAdjointSeq_conv_bounds {m p d : ℕ} {μ L μA LA : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hμA_pos : 0 < μA)
    (hμA_le : μA ≤ symmMinPosEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm))
    (hLA_ge : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) ≤ LA)
    {yStar y0 : PrimalDualVec m p d}
    (hyStar : yStar ∈ LinearMap.range (primalBlockOp B W γ))
    (hmin : IsMinOn (globallyDualObj f B W γ)
      (LinearMap.range (primalBlockOp B W γ) : Set (PrimalDualVec m p d)) yStar)
    (hy0 : y0 ∈ LinearMap.range (primalBlockOp B W γ)) (k : ℕ) :
    let MΦ := 2 * (LA / μ)
    let μΦ := μA / L
    let q := Real.sqrt (μΦ / MΦ)
    (Optimization.fenchelConjReal (liftedObj f)
        (globallyDualAdjointSeq f B W γ μ L μA LA (primalBlockAdj B W γ y0) k).cur -
      globallyDualObj f B W γ yStar ≤
        (1 - q) ^ k * ((MΦ + μΦ) / 2 * ‖y0 - yStar‖ ^ 2)) ∧
    ((μ / 2) * ‖Optimization.dualPrimalMap (liftedObj f)
        (globallyDualAdjointSeq f B W γ μ L μA LA (primalBlockAdj B W γ y0) k).cur -
      globallyDualPrimalMap f B W γ yStar‖ ^ 2 ≤
        (1 - q) ^ k * ((MΦ + μΦ) / 2 * ‖y0 - yStar‖ ^ 2)) := by
  obtain ⟨hgrad0, _⟩ := globallyDual_kkt_of_isMinOn_range hobj B hW γ hyStar hmin
  obtain ⟨hμ, hμL, hFconv, hFsmooth⟩ := liftedObj_smooth_and_convex hobj
  have hμALA : μA ≤ LA := hμA_le.trans
    ((symmMinPosEig_le_symmMaxEig (primalBlockGram_posSemidef B W γ hW)).trans hLA_ge)
  have hLA_bd : ∀ x, ‖primalBlockOpCLM B W γ x‖ ^ 2 ≤ LA * ‖x‖ ^ 2 := fun x ↦
    (norm_primalBlockOpCLM_sq_le B hW γ x).trans (mul_le_mul_of_nonneg_right hLA_ge (sq_nonneg _))
  have hμA_bd : ∀ y ∈ LinearMap.range (primalBlockOpCLM B W γ).toLinearMap,
      μA * ‖y‖ ^ 2 ≤ ‖primalBlockAdjCLM B W γ y‖ ^ 2 := fun y hy ↦
    (mul_le_mul_of_nonneg_right hμA_le (sq_nonneg _)).trans
      (le_norm_primalBlockAdjCLM_sq_of_mem_range B hW γ hy)
  exact ⟨Optimization.adjointDualIter_dual_sub_le hμ hμL hμA_pos hμALA hFconv hFsmooth
      (inner_primalBlockOpCLM_adj B W γ) hLA_bd le_rfl hμA_bd hyStar hgrad0 hy0 k,
    Optimization.adjointDualIter_primal_norm_sub_sq_le hμ hμL hμA_pos hμALA hFconv hFsmooth
      (inner_primalBlockOpCLM_adj B W γ) hLA_bd le_rfl hμA_bd hyStar hgrad0 hy0 k⟩

/-- **Geometric dual convergence of Algorithm 2**:
`F^*(p^k) - \Phi(y^*) \le (1 - q)^k \frac{M_\Phi + \mu_\Phi}{2} ‖y^0 - y^*‖^2`. -/
theorem globallyDualAdjointSeq_dual_sub_le {m p d : ℕ} {μ L μA LA : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hμA_pos : 0 < μA)
    (hμA_le : μA ≤ symmMinPosEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm))
    (hLA_ge : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) ≤ LA)
    {yStar y0 : PrimalDualVec m p d}
    (hyStar : yStar ∈ LinearMap.range (primalBlockOp B W γ))
    (hmin : IsMinOn (globallyDualObj f B W γ)
      (LinearMap.range (primalBlockOp B W γ) : Set (PrimalDualVec m p d)) yStar)
    (hy0 : y0 ∈ LinearMap.range (primalBlockOp B W γ)) (k : ℕ) :
    let MΦ := 2 * (LA / μ)
    let μΦ := μA / L
    let q := Real.sqrt (μΦ / MΦ)
    Optimization.fenchelConjReal (liftedObj f)
        (globallyDualAdjointSeq f B W γ μ L μA LA (primalBlockAdj B W γ y0) k).cur -
      globallyDualObj f B W γ yStar ≤
        (1 - q) ^ k * ((MΦ + μΦ) / 2 * ‖y0 - yStar‖ ^ 2) :=
  (globallyDualAdjointSeq_conv_bounds hobj B hW γ hμA_pos hμA_le hLA_ge hyStar hmin hy0 k).1

/-- **Geometric primal iterate convergence of Algorithm 2**:
`(\mu / 2) ‖\nabla F^*(p^k) - x^*‖^2 \le (1 - q)^k \frac{M_\Phi + \mu_\Phi}{2} ‖y^0 - y^*‖^2`. -/
theorem globallyDualAdjointSeq_primal_norm_sub_sq_le {m p d : ℕ} {μ L μA LA : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g) (B : Matrix (Fin p) (Fin d) ℝ)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (γ : ℝ)
    (hμA_pos : 0 < μA)
    (hμA_le : μA ≤ symmMinPosEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm))
    (hLA_ge : symmMaxEig (primalBlockGram B W γ)
      (primalBlockGram_isSymm B W γ hW.isHermitian.isSymm) ≤ LA)
    {yStar y0 : PrimalDualVec m p d}
    (hyStar : yStar ∈ LinearMap.range (primalBlockOp B W γ))
    (hmin : IsMinOn (globallyDualObj f B W γ)
      (LinearMap.range (primalBlockOp B W γ) : Set (PrimalDualVec m p d)) yStar)
    (hy0 : y0 ∈ LinearMap.range (primalBlockOp B W γ)) (k : ℕ) :
    let MΦ := 2 * (LA / μ)
    let μΦ := μA / L
    let q := Real.sqrt (μΦ / MΦ)
    (μ / 2) * ‖Optimization.dualPrimalMap (liftedObj f)
        (globallyDualAdjointSeq f B W γ μ L μA LA (primalBlockAdj B W γ y0) k).cur -
      globallyDualPrimalMap f B W γ yStar‖ ^ 2 ≤
        (1 - q) ^ k * ((MΦ + μΦ) / 2 * ‖y0 - yStar‖ ^ 2) :=
  (globallyDualAdjointSeq_conv_bounds hobj B hW γ hμA_pos hμA_le hLA_ge hyStar hmin hy0 k).2

private lemma geom_decay_le_of_log_bound {μ L μA LA εΦ D0 R : ℝ} {N : ℕ}
    (hμ : 0 < μ) (hμL : μ ≤ L) (hμA_pos : 0 < μA) (hμALA : μA ≤ LA)
    (hεΦ : 0 < εΦ) (hD0 : 0 ≤ D0)
    (hR : Real.sqrt (2 * (LA / μA) * (L / μ)) ≤ R)
    (hN : R * Real.log (max 1 (D0 / εΦ)) ≤ (N : ℝ)) :
    (1 - Real.sqrt ((μA / L) / (2 * (LA / μ)))) ^ N * D0 ≤ εΦ := by
  have hL : 0 < L := hμ.trans_le hμL
  have hLA : 0 < LA := hμA_pos.trans_le hμALA
  obtain ⟨_, _, hqIoo, _⟩ := Optimization.adjointDual_rate_bounds hμ hμL hμA_pos hμALA
  set q := Real.sqrt ((μA / L) / (2 * (LA / μ)))
  set K := Real.sqrt (2 * (LA / μA) * (L / μ))
  have hqK : q * K = 1 := by
    dsimp only [q, K]; rw [← Real.sqrt_mul (by positivity)]
    have hid : (μA / L) / (2 * (LA / μ)) * (2 * (LA / μA) * (L / μ)) = 1 := by
      field_simp [hμ.ne', hL.ne', hμA_pos.ne', hLA.ne']
    rw [hid, Real.sqrt_one]
  set M := max 1 (D0 / εΦ)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hstep1 := (mul_le_mul_of_nonneg_right hR (Real.log_nonneg (le_max_left _ _))).trans hN
  have hstep2 : Real.log M ≤ q * (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hstep1 hqIoo.1.le
    rwa [← mul_assoc, hqK, one_mul] at hmul
  have hq_exp : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have hpow_le : (1 - q) ^ N ≤ M⁻¹ :=
    (pow_le_pow_left₀ (sub_nonneg.2 hqIoo.2.le) hq_exp N).trans <| by
      rw [← Real.exp_nat_mul, show (N : ℝ) * -q = -q * N by ring,
        ← Real.exp_log hM_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
  exact (mul_le_mul_of_nonneg_right hpow_le hD0).trans
    ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hεΦ).1 (le_max_right 1 _))
      (inv_nonneg.2 hM_pos.le)).trans_eq (inv_mul_cancel_left₀ hM_pos.ne' εΦ))

/-- **Iteration complexity of the Globally Dual Method (`main.tex:247, 253-257`)**:
at optimal penalty scaling `\gamma_* = \sqrt{\lambda_{\min}^+(B^\top B)} / \lambda_{\min}^+(W)`,
`LA / \mu_A = \chi(B^\top B) + \chi^2(W)` and
`N = O(\sqrt{(L / \mu)(\chi(B^\top B) + \chi^2(W))} \log(1 / \varepsilon_\Phi))` iterations suffice
for `F^*(p^N) - \Phi(y^*) \le \varepsilon_\Phi` and
`(\mu / 2) ‖\nabla F^*(p^N) - x^*‖^2 \le \varepsilon_\Phi`. -/
theorem globallyDual_complexity {m p d : ℕ} {μ L εΦ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g)
    {B : Matrix (Fin p) (Fin d) ℝ} (hB0 : B ≠ 0)
    (hBker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ B.toEuclideanLin u = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hWker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ W.toEuclideanLin v = 0)
    (hεΦ : 0 < εΦ) :
    let γStar := Real.sqrt (symmMinPosEig (Bᵀ * B) (isSymm_gram B)) /
      symmMinPosEig W hW.isHermitian.isSymm
    let μA := symmMinPosEig (primalBlockGram B W γStar)
      (primalBlockGram_isSymm B W γStar hW.isHermitian.isSymm)
    let LA := symmMaxEig (primalBlockGram B W γStar)
      (primalBlockGram_isSymm B W γStar hW.isHermitian.isSymm)
    let χ := symmPosCond (Bᵀ * B) (isSymm_gram B) + symmPosCond W hW.isHermitian.isSymm ^ 2
    LA / μA = χ ∧
      ∀ {yStar y0 : PrimalDualVec m p d},
        yStar ∈ LinearMap.range (primalBlockOp B W γStar) →
        IsMinOn (globallyDualObj f B W γStar)
          (LinearMap.range (primalBlockOp B W γStar) : Set (PrimalDualVec m p d)) yStar →
        y0 ∈ LinearMap.range (primalBlockOp B W γStar) →
        ∀ {N : ℕ},
          let D0 := (2 * (LA / μ) + μA / L) / 2 * ‖y0 - yStar‖ ^ 2
          Real.sqrt (2 * χ * (L / μ)) * Real.log (max 1 (D0 / εΦ)) ≤ (N : ℝ) →
          let seq := globallyDualAdjointSeq f B W γStar μ L μA LA (primalBlockAdj B W γStar y0)
          Optimization.fenchelConjReal (liftedObj f) (seq N).cur -
              globallyDualObj f B W γStar yStar ≤ εΦ ∧
            (μ / 2) * ‖Optimization.dualPrimalMap (liftedObj f) (seq N).cur -
              globallyDualPrimalMap f B W γStar yStar‖ ^ 2 ≤ εΦ := by
  intro γStar μA LA χ
  have hcond : LA / μA = χ := by
    have h := primalBlockGram_cond_min_at_gammaStar hB0 hBker hW hW0 hWker
    dsimp only [LA, μA, χ] at h ⊢; simp only [symmPosCond_def] at h ⊢; exact h
  have haMin := symmMinPosEig_pos_of_ne_zero (gram_posSemidef B) (gram_ne_zero_of_ne_zero hB0)
  have hwMin := symmMinPosEig_pos_of_ne_zero hW hW0
  have hγStar : γStar ≠ 0 := (div_pos (Real.sqrt_pos.2 haMin) hwMin).ne'
  have hμA_pos : 0 < μA := by
    dsimp only [μA]
    rw [primalBlockGram_symmMinPosEig_eq hB0 hBker hW hW0 hWker hγStar]
    exact lt_min haMin (mul_pos (sq_pos_of_ne_zero hγStar) (sq_pos_of_pos hwMin))
  have hμALA : μA ≤ LA := symmMinPosEig_le_symmMaxEig (primalBlockGram_posSemidef B W γStar hW)
  refine ⟨hcond, fun {yStar y0} hyStar hmin hy0 {N} hN ↦ ?_⟩
  have hμ : 0 < μ := hobj.1
  have hμL : μ ≤ L := hobj.2.1
  have hL : 0 < L := hμ.trans_le hμL
  have hLA_pos : 0 < LA := hμA_pos.trans_le hμALA
  have hD0 : 0 ≤ (2 * (LA / μ) + μA / L) / 2 * ‖y0 - yStar‖ ^ 2 := by positivity
  have hdecay := geom_decay_le_of_log_bound hμ hμL hμA_pos hμALA hεΦ hD0 (by rw [hcond]) hN
  obtain ⟨h1, h2⟩ := globallyDualAdjointSeq_conv_bounds hobj B hW γStar hμA_pos le_rfl le_rfl
    hyStar hmin hy0 N
  exact ⟨h1.trans hdecay, h2.trans hdecay⟩

/-- **Chebyshev-accelerated Globally Dual Method complexity (`main.tex:288-294`)**:
replacing `W` by `W_tilde = P_K(W)` (`K = \max\{1, \lceil\sqrt{\chi(W)}\rceil\}`) and `B^\top B` by
`B_tilde^\top B_tilde = P_M(B^\top B)` (`M = \max\{1, \lceil\sqrt{\chi(B^\top B)}\rceil\}`) yields
`LA / \mu_A \le 12`, reaching dual gap `\le \varepsilon_\Phi` in
`N = O(\sqrt{L / \mu} \log(1 / \varepsilon_\Phi))` gradient evaluations per node, at most `N K`
communication rounds, and at most `2 N M` multiplications by `B, B^\top` per node. -/
theorem chebyshevGloballyDual_complexity {m p d : ℕ} {μ L εΦ : ℝ}
    {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hobj : IsSmoothStronglyConvexObj μ L f g)
    {B : Matrix (Fin p) (Fin d) ℝ} (hB0 : B ≠ 0)
    (hBker : ∃ u : EuclideanSpace ℝ (Fin d), u ≠ 0 ∧ B.toEuclideanLin u = 0)
    {W : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosSemidef) (hW0 : W ≠ 0)
    (hWker : ∃ v : EuclideanSpace ℝ (Fin m), v ≠ 0 ∧ W.toEuclideanLin v = 0)
    (hεΦ : 0 < εΦ) :
    let K := max 1 ⌈Real.sqrt (symmPosCond W hW.isHermitian.isSymm)⌉₊
    let M := max 1 ⌈Real.sqrt (symmPosCond (Bᵀ * B) (isSymm_gram B))⌉₊
    let pW := chebyshevFilterPoly (symmMinPosEig W hW.isHermitian.isSymm)
      (symmMaxEig W hW.isHermitian.isSymm) K
    let pB := chebyshevFilterPoly (symmMinPosEig (Bᵀ * B) (isSymm_gram B))
      (symmMaxEig (Bᵀ * B) (isSymm_gram B)) M
    ∃ (W_tilde : Matrix (Fin m) (Fin m) ℝ) (hW_tilde : W_tilde.PosSemidef)
      (B_tilde : Matrix (Fin d) (Fin d) ℝ),
      W_tilde = Polynomial.aeval W pW ∧
      B_tildeᵀ * B_tilde = Polynomial.aeval (Bᵀ * B) pB ∧
      pW.natDegree ≤ K ∧
      2 * pB.natDegree ≤ 2 * M ∧
      let γStar := Real.sqrt (symmMinPosEig (B_tildeᵀ * B_tilde) (isSymm_gram B_tilde)) /
        symmMinPosEig W_tilde hW_tilde.isHermitian.isSymm
      let μA := symmMinPosEig (primalBlockGram B_tilde W_tilde γStar)
        (primalBlockGram_isSymm B_tilde W_tilde γStar hW_tilde.isHermitian.isSymm)
      let LA := symmMaxEig (primalBlockGram B_tilde W_tilde γStar)
        (primalBlockGram_isSymm B_tilde W_tilde γStar hW_tilde.isHermitian.isSymm)
      ∀ {yStar y0 : PrimalDualVec m d d},
        yStar ∈ LinearMap.range (primalBlockOp B_tilde W_tilde γStar) →
        IsMinOn (globallyDualObj f B_tilde W_tilde γStar)
          (LinearMap.range (primalBlockOp B_tilde W_tilde γStar) : Set (PrimalDualVec m d d))
          yStar →
        y0 ∈ LinearMap.range (primalBlockOp B_tilde W_tilde γStar) →
        ∀ {N : ℕ},
          let D0 := (2 * (LA / μ) + μA / L) / 2 * ‖y0 - yStar‖ ^ 2
          Real.sqrt 24 * Real.sqrt (L / μ) * Real.log (max 1 (D0 / εΦ)) ≤ (N : ℝ) →
          let seq := globallyDualAdjointSeq f B_tilde W_tilde γStar μ L μA LA
            (primalBlockAdj B_tilde W_tilde γStar y0)
          Optimization.fenchelConjReal (liftedObj f) (seq N).cur -
              globallyDualObj f B_tilde W_tilde γStar yStar ≤ εΦ ∧
            (μ / 2) * ‖Optimization.dualPrimalMap (liftedObj f) (seq N).cur -
              globallyDualPrimalMap f B_tilde W_tilde γStar yStar‖ ^ 2 ≤ εΦ ∧
            N * pW.natDegree ≤ N * K ∧
            N * (2 * pB.natDegree) ≤ 2 * N * M := by
  intro K M pW pB
  obtain ⟨hW_tilde, B_tilde, hB_gram, hdegW, hdegB, hkerW, hkerB, hcond12⟩ :=
    chebyshevAPDG_cond_le_twelve hB0 hBker hW hW0 hWker
  set W_tilde := Polynomial.aeval W pW
  refine ⟨W_tilde, hW_tilde, B_tilde, rfl, hB_gram, hdegW, Nat.mul_le_mul_left 2 hdegB, ?_⟩
  intro γStar μA LA yStar y0 hyStar hmin hy0 N D0 hN
  have hμ : 0 < μ := hobj.1
  have hμL : μ ≤ L := hobj.2.1
  have hL : 0 < L := hμ.trans_le hμL
  have hW_tilde0 : W_tilde ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_vec_ne_zero_of_matrix_ne_zero hW0
    intro h0; exact hv ((hkerW v).1 (by rw [h0]; simp))
  have hB_tilde0 : B_tilde ≠ 0 := by
    obtain ⟨u, hu⟩ := exists_vec_ne_zero_of_matrix_ne_zero hB0
    intro h0; exact hu ((hkerB u).1 (by rw [h0]; simp))
  have haMin := symmMinPosEig_pos_of_ne_zero (gram_posSemidef B_tilde)
    (gram_ne_zero_of_ne_zero hB_tilde0)
  have hwMin := symmMinPosEig_pos_of_ne_zero hW_tilde hW_tilde0
  have hγStar : γStar ≠ 0 := (div_pos (Real.sqrt_pos.2 haMin) hwMin).ne'
  obtain ⟨u₀, hu₀0, hu₀⟩ := hBker
  obtain ⟨v₀, hv₀0, hv₀⟩ := hWker
  have hμA_pos : 0 < μA := by
    dsimp only [μA]
    rw [primalBlockGram_symmMinPosEig_eq hB_tilde0 ⟨u₀, hu₀0, (hkerB u₀).2 hu₀⟩
      hW_tilde hW_tilde0 ⟨v₀, hv₀0, (hkerW v₀).2 hv₀⟩ hγStar]
    exact lt_min haMin (mul_pos (sq_pos_of_ne_zero hγStar) (sq_pos_of_pos hwMin))
  have hμALA : μA ≤ LA := symmMinPosEig_le_symmMaxEig
    (primalBlockGram_posSemidef B_tilde W_tilde γStar hW_tilde)
  have hLA_pos : 0 < LA := hμA_pos.trans_le hμALA
  have hD0 : 0 ≤ D0 := by dsimp only [D0]; positivity
  have hcond_le : LA / μA ≤ 12 := by rw [← symmPosCond_def]; exact hcond12
  have hrate_le : Real.sqrt (2 * (LA / μA) * (L / μ)) ≤ Real.sqrt 24 * Real.sqrt (L / μ) := by
    rw [Real.sqrt_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  have hdecay := geom_decay_le_of_log_bound hμ hμL hμA_pos hμALA hεΦ hD0 hrate_le hN
  obtain ⟨h1, h2⟩ := globallyDualAdjointSeq_conv_bounds hobj B_tilde hW_tilde γStar hμA_pos
    le_rfl le_rfl hyStar hmin hy0 N
  refine ⟨h1.trans hdecay, h2.trans hdecay, Nat.mul_le_mul_left N hdegW, ?_⟩
  calc N * (2 * pB.natDegree) ≤ N * (2 * M) :=
        Nat.mul_le_mul_left N (Nat.mul_le_mul_left 2 hdegB)
    _ = 2 * N * M := by ring

end GloballyDualAlgorithm

end Papers.arxiv_2207_04555

end
