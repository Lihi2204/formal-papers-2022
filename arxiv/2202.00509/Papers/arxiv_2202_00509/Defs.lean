module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luo Luo, Haishan Ye, "Decentralized
   Stochastic Variance Reduced Extragradient Method", arXiv:2202.00509v1,
   https://arxiv.org/abs/2202.00509v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00509.GossipDefs
public import PaperLib.Optimization.Minimax.StrongSaddle

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Strong

/-!
# Problem Setting, Regularity Assumptions, Projections, and Non-Vacuity Witnesses

Finite-sum minimax objectives, partial Fréchet gradients, aggregate saddle gradient operators,
component smoothness and global convexity-concavity assumptions, metric projections, foundational
variational and projected-consensus lemmas, counterexample to the unsquared strong-monotonicity
display in Lemma A.4, and concrete multi-agent joint non-vacuity witnesses for Luo and Ye,
"Decentralized Stochastic Variance Reduced Extragradient Method" (`arXiv:2202.00509`).

## Main declarations

* **Objectives, partial gradients, and saddle operators**:
  `ZPoint`, `localObjective`, `globalObjective`, `localPartialGradX`, `localPartialGradY`,
  `globalPartialGradX`, `globalPartialGradY`, `compSaddleGrad`, `localSaddleGrad`,
  `globalSaddleGrad`, `aggSaddleGrad`, `HasPartialGrads`, `hasPartialGrads_of_hasFDerivAt`.
* **Assumptions (`asm:smooth`, `asm:cc`, `asm:scsc`, `asm:constrained`)**:
  `IsComponentSmooth`, `IsComponentSmooth.aggSaddleGrad_lipschitz` (`lem:smooth-b`),
  `IsGlobalConvexConcave`, `isGlobalConvexConcave_iff_firstOrder`,
  `IsGlobalStronglyConvexConcave`, `isGlobalStronglyConvexConcave_iff_perturb`,
  `IsGlobalStronglyConvexConcave.mu_le_L`,
  `IsGlobalStronglyConvexConcave.existsUnique_saddlePoint_univ`, `IsCompactConvexDomain`,
  `IsGlobalStronglyConvexConcave.existsUnique_saddlePoint_domain`.
* **Projections, foundational lemmas, errata, and witnesses**:
  `projZ`, `projAgg`, `lem_mm_monotone`, `lem_mm_strongly_monotone`,
  `erratum_lem_mm_unsquared_counterexample`, `lem_optimal`, `saddleGap_le_inner_globalSaddleGrad`,
  `lem_proj`, `lem_proj_dc`, `lem_proj_dc_mean`, `norm_sub_replicateLp_agentMean_le_sqrt_mul_diam`,
  `quadSaddle`, `witness_scsc_unconstrained`, `witness_scsc_constrained`,
  `witness_cc_constrained`.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_00509

/-! ### 1. Finite-Sum Minimax Objectives, Gradients, and Aggregate Saddle Operators -/

section ObjectivesAndOperators

/-- Joint primal-dual point `(x, y)` in the `L²`-product space `WithLp 2 (E₁ × E₂)`. -/
abbrev ZPoint (E₁ E₂ : Type*) := WithLp 2 (E₁ × E₂)

section ScalarObjectives

variable {E₁ E₂ : Type*} {m n : ℕ}

/-- Local finite-sum minimax objective `f_i(x, y) = n⁻¹ * ∑ j, f_{i,j}(x, y)` on agent `i`. -/
noncomputable def localObjective (f : Fin m → Fin n → E₁ → E₂ → ℝ) (i : Fin m)
    (x : E₁) (y : E₂) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, f i j x y

theorem localObjective_def (f : Fin m → Fin n → E₁ → E₂ → ℝ) (i : Fin m) :
    localObjective f i = fun x y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f i j x y := by rfl

@[simp]
theorem localObjective_apply (f : Fin m → Fin n → E₁ → E₂ → ℝ) (i : Fin m) (x : E₁) (y : E₂) :
    localObjective f i x y = (n : ℝ)⁻¹ * ∑ j : Fin n, f i j x y := by rfl

/-- Global decentralized objective `f(x, y) = m⁻¹ * ∑ i, localObjective f i x y`. -/
noncomputable def globalObjective (f : Fin m → Fin n → E₁ → E₂ → ℝ) (x : E₁) (y : E₂) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, localObjective f i x y

theorem globalObjective_def (f : Fin m → Fin n → E₁ → E₂ → ℝ) :
    globalObjective f = fun x y ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, localObjective f i x y := by rfl

@[simp]
theorem globalObjective_apply (f : Fin m → Fin n → E₁ → E₂ → ℝ) (x : E₁) (y : E₂) :
    globalObjective f x y = (m : ℝ)⁻¹ * ∑ i : Fin m, localObjective f i x y := by rfl

end ScalarObjectives

section PartialGradX

variable {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁] {m n : ℕ}

/-- Local partial gradient in `x` on agent `i`: `n⁻¹ • ∑ j, gx i j x y`. -/
noncomputable def localPartialGradX (gx : Fin m → Fin n → E₁ → E₂ → E₁) (i : Fin m)
    (x : E₁) (y : E₂) : E₁ :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, gx i j x y

theorem localPartialGradX_def (gx : Fin m → Fin n → E₁ → E₂ → E₁) (i : Fin m) :
    localPartialGradX gx i = fun x y ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, gx i j x y := by rfl

@[simp]
theorem localPartialGradX_apply (gx : Fin m → Fin n → E₁ → E₂ → E₁) (i : Fin m)
    (x : E₁) (y : E₂) :
    localPartialGradX gx i x y = (n : ℝ)⁻¹ • ∑ j : Fin n, gx i j x y := by rfl

/-- Global partial gradient in `x`: `m⁻¹ • ∑ i, localPartialGradX gx i x y`. -/
noncomputable def globalPartialGradX (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (x : E₁) (y : E₂) : E₁ :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, localPartialGradX gx i x y

theorem globalPartialGradX_def (gx : Fin m → Fin n → E₁ → E₂ → E₁) :
    globalPartialGradX gx = fun x y ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, localPartialGradX gx i x y := by rfl

@[simp]
theorem globalPartialGradX_apply (gx : Fin m → Fin n → E₁ → E₂ → E₁) (x : E₁) (y : E₂) :
    globalPartialGradX gx x y = (m : ℝ)⁻¹ • ∑ i : Fin m, localPartialGradX gx i x y := by rfl

end PartialGradX

section PartialGradY

variable {E₁ E₂ : Type*} [AddCommMonoid E₂] [Module ℝ E₂] {m n : ℕ}

/-- Local partial gradient in `y` on agent `i`: `n⁻¹ • ∑ j, gy i j x y`. -/
noncomputable def localPartialGradY (gy : Fin m → Fin n → E₁ → E₂ → E₂) (i : Fin m)
    (x : E₁) (y : E₂) : E₂ :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, gy i j x y

theorem localPartialGradY_def (gy : Fin m → Fin n → E₁ → E₂ → E₂) (i : Fin m) :
    localPartialGradY gy i = fun x y ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, gy i j x y := by rfl

@[simp]
theorem localPartialGradY_apply (gy : Fin m → Fin n → E₁ → E₂ → E₂) (i : Fin m)
    (x : E₁) (y : E₂) :
    localPartialGradY gy i x y = (n : ℝ)⁻¹ • ∑ j : Fin n, gy i j x y := by rfl

/-- Global partial gradient in `y`: `m⁻¹ • ∑ i, localPartialGradY gy i x y`. -/
noncomputable def globalPartialGradY (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (x : E₁) (y : E₂) : E₂ :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, localPartialGradY gy i x y

theorem globalPartialGradY_def (gy : Fin m → Fin n → E₁ → E₂ → E₂) :
    globalPartialGradY gy = fun x y ↦ (m : ℝ)⁻¹ • ∑ i : Fin m, localPartialGradY gy i x y := by rfl

@[simp]
theorem globalPartialGradY_apply (gy : Fin m → Fin n → E₁ → E₂ → E₂) (x : E₁) (y : E₂) :
    globalPartialGradY gy x y = (m : ℝ)⁻¹ • ∑ i : Fin m, localPartialGradY gy i x y := by rfl

end PartialGradY

section SaddleOperators

section CompSaddle

variable {E₁ E₂ : Type*} [Neg E₂] {m n : ℕ}

/-- Component saddle gradient operator `g_{i,j} = (gx i j, -gy i j)` via
`Optimization.saddleGradOp`. -/
def compSaddleGrad (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (i : Fin m) (j : Fin n) : ZPoint E₁ E₂ → ZPoint E₁ E₂ :=
  Optimization.saddleGradOp (gx i j) (gy i j)

theorem compSaddleGrad_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (i : Fin m) (j : Fin n) :
    compSaddleGrad gx gy i j = Optimization.saddleGradOp (gx i j) (gy i j) := by rfl

@[simp]
theorem compSaddleGrad_apply (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (i : Fin m) (j : Fin n) (z : ZPoint E₁ E₂) :
    compSaddleGrad gx gy i j z = Optimization.saddleGradOp (gx i j) (gy i j) z := by rfl

end CompSaddle

section LocalGlobalAgg

variable {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂] {m n : ℕ}

/-- Agent-`i` local saddle gradient operator
`g_i = (localPartialGradX gx i, -localPartialGradY gy i)`. -/
noncomputable def localSaddleGrad (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (i : Fin m) : ZPoint E₁ E₂ → ZPoint E₁ E₂ :=
  Optimization.saddleGradOp (localPartialGradX gx i) (localPartialGradY gy i)

theorem localSaddleGrad_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (i : Fin m) :
    localSaddleGrad gx gy i =
      Optimization.saddleGradOp (localPartialGradX gx i) (localPartialGradY gy i) := by rfl

@[simp]
theorem localSaddleGrad_apply (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (i : Fin m) (z : ZPoint E₁ E₂) :
    localSaddleGrad gx gy i z =
      Optimization.saddleGradOp (localPartialGradX gx i) (localPartialGradY gy i) z := by rfl

/-- Global saddle gradient operator `g = (globalPartialGradX gx, -globalPartialGradY gy)`. -/
noncomputable def globalSaddleGrad (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) : ZPoint E₁ E₂ → ZPoint E₁ E₂ :=
  Optimization.saddleGradOp (globalPartialGradX gx) (globalPartialGradY gy)

theorem globalSaddleGrad_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) :
    globalSaddleGrad gx gy =
      Optimization.saddleGradOp (globalPartialGradX gx) (globalPartialGradY gy) := by rfl

@[simp]
theorem globalSaddleGrad_apply (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (z : ZPoint E₁ E₂) :
    globalSaddleGrad gx gy z =
      Optimization.saddleGradOp (globalPartialGradX gx) (globalPartialGradY gy) z := by rfl

/-- Aggregate agent saddle gradient operator `\mathbf{g}(\mathbf{z})` stacking
`localSaddleGrad gx gy i (vz i)` across `i : Fin m`. -/
noncomputable def aggSaddleGrad (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  WithLp.toLp 2 fun i ↦ localSaddleGrad gx gy i (vz i)

theorem aggSaddleGrad_def (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    aggSaddleGrad gx gy vz = WithLp.toLp 2 fun i ↦ localSaddleGrad gx gy i (vz i) := by rfl

@[simp, grind =]
theorem aggSaddleGrad_apply (gx : Fin m → Fin n → E₁ → E₂ → E₁)
    (gy : Fin m → Fin n → E₁ → E₂ → E₂) (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂)
    (i : Fin m) :
    aggSaddleGrad gx gy vz i = localSaddleGrad gx gy i (vz i) := by rfl

end LocalGlobalAgg

theorem localSaddleGrad_eq_avg_compSaddleGrad {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {m n : ℕ}
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (i : Fin m) (z : ZPoint E₁ E₂) :
    localSaddleGrad gx gy i z = (n : ℝ)⁻¹ • ∑ j : Fin n, compSaddleGrad gx gy i j z := by
  apply (WithLp.equiv 2 (E₁ × E₂)).injective
  ext <;> simp [Optimization.saddleGradOp_def, Prod.fst_sum, Prod.snd_sum,
    Finset.sum_neg_distrib, smul_neg]

theorem globalSaddleGrad_eq_avg_localSaddleGrad {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] {m n : ℕ}
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (z : ZPoint E₁ E₂) :
    globalSaddleGrad gx gy z = (m : ℝ)⁻¹ • ∑ i : Fin m, localSaddleGrad gx gy i z := by
  apply (WithLp.equiv 2 (E₁ × E₂)).injective
  ext <;> simp [Optimization.saddleGradOp_def, Prod.fst_sum, Prod.snd_sum,
    Finset.sum_neg_distrib, smul_neg]

theorem agentMean_aggSaddleGrad_replicateLp {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℝ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {m n : ℕ} (_hm : 0 < m)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂)
    (z : ZPoint E₁ E₂) :
    Matrix.agentMean (aggSaddleGrad gx gy (replicateLp z)) = globalSaddleGrad gx gy z := by
  rw [Matrix.agentMean_def, globalSaddleGrad_eq_avg_localSaddleGrad, Fintype.card_fin]
  congr 1
  simp only [aggSaddleGrad_apply, replicateLp_apply]

theorem norm_saddleGradOp_sub_eq {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) (z z' : ZPoint E₁ E₂) :
    ‖Optimization.saddleGradOp gx gy z - Optimization.saddleGradOp gx gy z'‖ =
      ‖WithLp.toLp 2
          (gx (WithLp.ofLp z).1 (WithLp.ofLp z).2, gy (WithLp.ofLp z).1 (WithLp.ofLp z).2) -
        WithLp.toLp 2
          (gx (WithLp.ofLp z').1 (WithLp.ofLp z').2,
            gy (WithLp.ofLp z').1 (WithLp.ofLp z').2)‖ := by
  have hsq :
      ‖Optimization.saddleGradOp gx gy z - Optimization.saddleGradOp gx gy z'‖ ^ 2 =
        ‖WithLp.toLp 2
            (gx (WithLp.ofLp z).1 (WithLp.ofLp z).2, gy (WithLp.ofLp z).1 (WithLp.ofLp z).2) -
          WithLp.toLp 2
            (gx (WithLp.ofLp z').1 (WithLp.ofLp z').2,
              gy (WithLp.ofLp z').1 (WithLp.ofLp z').2)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [WithLp.sub_fst, WithLp.sub_snd, Optimization.saddleGradOp_fst,
      Optimization.saddleGradOp_snd, WithLp.toLp_fst, WithLp.toLp_snd, neg_sub_neg, norm_sub_rev]
    rfl
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

end SaddleOperators

section PartialGrads

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Joint partial Fréchet gradient predicate on `E₁ × E₂`. -/
def HasPartialGrads (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) : Prop :=
  ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x ∧
    HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y

theorem hasPartialGrads_def (f : E₁ → E₂ → ℝ) (gx : E₁ → E₂ → E₁) (gy : E₁ → E₂ → E₂) :
    HasPartialGrads f gx gy =
      (∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x ∧
        HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y) := by rfl

@[simp]
theorem hasPartialGrads_iff {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂} :
    HasPartialGrads f gx gy ↔
      ∀ x y, HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x ∧
        HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y := by exact Iff.rfl

theorem HasPartialGrads.fst {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (h : HasPartialGrads f gx gy) (x : E₁) (y : E₂) :
    HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x := (h x y).1

theorem HasPartialGrads.snd {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (h : HasPartialGrads f gx gy) (x : E₁) (y : E₂) :
    HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y := (h x y).2

theorem hasPartialGrads_of_hasFDerivAt {f : E₁ → E₂ → ℝ} {gx : E₁ → E₂ → E₁} {gy : E₁ → E₂ → E₂}
    (hf : ∀ z : ZPoint E₁ E₂,
      HasFDerivAt (fun w : ZPoint E₁ E₂ ↦ f (WithLp.ofLp w).1 (WithLp.ofLp w).2)
        (innerSL ℝ (WithLp.toLp 2 (gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          gy (WithLp.ofLp z).1 (WithLp.ofLp z).2))) z) :
    HasPartialGrads f gx gy := by
  intro x y
  refine ⟨?_, ?_⟩
  · let ι₁ : E₁ →L[ℝ] ZPoint E₁ E₂ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ E₁ E₂)
    have hadd₁ : (fun x' : E₁ ↦ WithLp.toLp 2 (x', y)) =
        fun x' ↦ ι₁ x' + WithLp.toLp 2 (0, y) := by
      funext x'; apply (WithLp.equiv 2 (E₁ × E₂)).injective; simp [ι₁]
    have hpath₁ : HasFDerivAt (fun x' : E₁ ↦ WithLp.toLp 2 (x', y)) ι₁ x :=
      hadd₁ ▸ ι₁.hasFDerivAt.add_const _
    refine ((hf (WithLp.toLp 2 (x, y))).comp x hpath₁).congr_fderiv ?_
    ext u; simp [ι₁, WithLp.prod_inner_apply]
  · let ι₂ : E₂ →L[ℝ] ZPoint E₁ E₂ :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ E₁ E₂)
    have hadd₂ : (fun y' : E₂ ↦ WithLp.toLp 2 (x, y')) =
        fun y' ↦ ι₂ y' + WithLp.toLp 2 (x, 0) := by
      funext y'; apply (WithLp.equiv 2 (E₁ × E₂)).injective; simp [ι₂]
    have hpath₂ : HasFDerivAt (fun y' : E₂ ↦ WithLp.toLp 2 (x, y')) ι₂ y :=
      hadd₂ ▸ ι₂.hasFDerivAt.add_const _
    refine ((hf (WithLp.toLp 2 (x, y))).comp y hpath₂).congr_fderiv ?_
    ext v; simp [ι₂, WithLp.prod_inner_apply]

theorem hasPartialGrads_localObjective
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} {i : Fin m}
    (h : ∀ j, HasPartialGrads (f i j) (gx i j) (gy i j)) :
    HasPartialGrads (localObjective f i) (localPartialGradX gx i) (localPartialGradY gy i) := by
  intro x y
  refine ⟨?_, ?_⟩
  · have hsum : HasFDerivAt (fun x' ↦ ∑ j : Fin n, f i j x' y)
        (∑ j : Fin n, innerSL ℝ (gx i j x y)) x :=
      HasFDerivAt.fun_sum fun j _ ↦ (h j).fst x y
    refine (hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp [localPartialGradX_apply]
  · have hsum : HasFDerivAt (fun y' ↦ ∑ j : Fin n, f i j x y')
        (∑ j : Fin n, innerSL ℝ (gy i j x y)) y :=
      HasFDerivAt.fun_sum fun j _ ↦ (h j).snd x y
    refine (hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp [localPartialGradY_apply]

theorem hasPartialGrads_globalObjective
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (h : ∀ i j, HasPartialGrads (f i j) (gx i j) (gy i j)) :
    HasPartialGrads (globalObjective f) (globalPartialGradX gx) (globalPartialGradY gy) := by
  have hloc := fun i ↦ hasPartialGrads_localObjective (h i)
  intro x y
  refine ⟨?_, ?_⟩
  · have hsum : HasFDerivAt (fun x' ↦ ∑ i : Fin m, localObjective f i x' y)
        (∑ i : Fin m, innerSL ℝ (localPartialGradX gx i x y)) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hloc i).fst x y
    refine (hsum.const_smul (m : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp [globalPartialGradX_apply]
  · have hsum : HasFDerivAt (fun y' ↦ ∑ i : Fin m, localObjective f i x y')
        (∑ i : Fin m, innerSL ℝ (localPartialGradY gy i x y)) y :=
      HasFDerivAt.fun_sum fun i _ ↦ (hloc i).snd x y
    refine (hsum.const_smul (m : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp [globalPartialGradY_apply]

end PartialGrads

end ObjectivesAndOperators

/-! ### 2. Problem Assumptions (`asm:smooth`, `asm:cc`, `asm:scsc`, `asm:constrained`) -/

section Assumptions

private lemma inv_nat_mul_cast_le_one (k : ℕ) : (k : ℝ)⁻¹ * k ≤ 1 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hk)]

section SmoothAssumption

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- Component `L`-smoothness assumption (`asm:smooth`): `0 < L` and every component `f_{i,j}` has
a globally `L`-Lipschitz joint gradient `(gx i j, gy i j)` on `ZPoint E₁ E₂`. -/
def IsComponentSmooth (L : ℝ) (f : Fin m → Fin n → E₁ → E₂ → ℝ)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂) : Prop :=
  0 < L ∧ ∀ i j, TauCeti.HasLipschitzGrad L
    (fun z : ZPoint E₁ E₂ ↦ f i j (WithLp.ofLp z).1 (WithLp.ofLp z).2)
    (fun z ↦ WithLp.toLp 2
      (gx i j (WithLp.ofLp z).1 (WithLp.ofLp z).2, gy i j (WithLp.ofLp z).1 (WithLp.ofLp z).2))

theorem isComponentSmooth_def (L : ℝ) (f : Fin m → Fin n → E₁ → E₂ → ℝ)
    (gx : Fin m → Fin n → E₁ → E₂ → E₁) (gy : Fin m → Fin n → E₁ → E₂ → E₂) :
    IsComponentSmooth L f gx gy =
      (0 < L ∧ ∀ i j, TauCeti.HasLipschitzGrad L
        (fun z : ZPoint E₁ E₂ ↦ f i j (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (fun z ↦ WithLp.toLp 2
          (gx i j (WithLp.ofLp z).1 (WithLp.ofLp z).2,
            gy i j (WithLp.ofLp z).1 (WithLp.ofLp z).2))) := by rfl

theorem isComponentSmooth_iff {L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂} :
    IsComponentSmooth L f gx gy ↔
      0 < L ∧ ∀ i j, TauCeti.HasLipschitzGrad L
        (fun z : ZPoint E₁ E₂ ↦ f i j (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (fun z ↦ WithLp.toLp 2
          (gx i j (WithLp.ofLp z).1 (WithLp.ofLp z).2,
            gy i j (WithLp.ofLp z).1 (WithLp.ofLp z).2)) := by exact Iff.rfl

namespace IsComponentSmooth

variable {L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
  {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}

theorem pos (h : IsComponentSmooth L f gx gy) : 0 < L := h.1
theorem nonneg (h : IsComponentSmooth L f gx gy) : 0 ≤ L := h.1.le

theorem hasLipschitzGrad (h : IsComponentSmooth L f gx gy) (i : Fin m) (j : Fin n) :
    TauCeti.HasLipschitzGrad L
      (fun z : ZPoint E₁ E₂ ↦ f i j (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2
        (gx i j (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          gy i j (WithLp.ofLp z).1 (WithLp.ofLp z).2)) := h.2 i j

theorem hasPartialGrads_comp (h : IsComponentSmooth L f gx gy) (i : Fin m) (j : Fin n) :
    HasPartialGrads (f i j) (gx i j) (gy i j) :=
  hasPartialGrads_of_hasFDerivAt (h.hasLipschitzGrad i j).hasFDerivAt

theorem hasPartialGrads_localObjective (h : IsComponentSmooth L f gx gy) (i : Fin m) :
    HasPartialGrads (localObjective f i) (localPartialGradX gx i) (localPartialGradY gy i) :=
  Papers.arxiv_2202_00509.hasPartialGrads_localObjective (h.hasPartialGrads_comp i)

theorem hasPartialGrads_globalObjective (h : IsComponentSmooth L f gx gy) :
    HasPartialGrads (globalObjective f) (globalPartialGradX gx) (globalPartialGradY gy) :=
  Papers.arxiv_2202_00509.hasPartialGrads_globalObjective h.hasPartialGrads_comp

theorem compSaddleGrad_lipschitz (h : IsComponentSmooth L f gx gy) (i : Fin m) (j : Fin n)
    (z z' : ZPoint E₁ E₂) :
    ‖compSaddleGrad gx gy i j z - compSaddleGrad gx gy i j z'‖ ≤ L * ‖z - z'‖ := by
  rw [compSaddleGrad_apply, compSaddleGrad_apply, norm_saddleGradOp_sub_eq]
  exact (h.hasLipschitzGrad i j).lipschitz z z'

theorem localSaddleGrad_lipschitz (h : IsComponentSmooth L f gx gy) (i : Fin m)
    (z z' : ZPoint E₁ E₂) :
    ‖localSaddleGrad gx gy i z - localSaddleGrad gx gy i z'‖ ≤ L * ‖z - z'‖ := by
  rw [localSaddleGrad_eq_avg_compSaddleGrad, localSaddleGrad_eq_avg_compSaddleGrad, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (compSaddleGrad gx gy i j z - compSaddleGrad gx gy i j z')‖
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖compSaddleGrad gx gy i j z - compSaddleGrad gx gy i j z'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, L * ‖z - z'‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ h.compSaddleGrad_lipschitz i j z z')
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((n : ℝ)⁻¹ * n) * (L * ‖z - z'‖) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (L * ‖z - z'‖) :=
        mul_le_mul_of_nonneg_right (inv_nat_mul_cast_le_one n)
          (mul_nonneg h.nonneg (norm_nonneg _))
    _ = L * ‖z - z'‖ := one_mul _

theorem globalSaddleGrad_lipschitz (h : IsComponentSmooth L f gx gy) (z z' : ZPoint E₁ E₂) :
    ‖globalSaddleGrad gx gy z - globalSaddleGrad gx gy z'‖ ≤ L * ‖z - z'‖ := by
  rw [globalSaddleGrad_eq_avg_localSaddleGrad, globalSaddleGrad_eq_avg_localSaddleGrad, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, (localSaddleGrad gx gy i z - localSaddleGrad gx gy i z')‖
      ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖localSaddleGrad gx gy i z - localSaddleGrad gx gy i z'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ ≤ (m : ℝ)⁻¹ * ∑ _i : Fin m, L * ‖z - z'‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ h.localSaddleGrad_lipschitz i z z')
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = ((m : ℝ)⁻¹ * m) * (L * ‖z - z'‖) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (L * ‖z - z'‖) :=
        mul_le_mul_of_nonneg_right (inv_nat_mul_cast_le_one m)
          (mul_nonneg h.nonneg (norm_nonneg _))
    _ = L * ‖z - z'‖ := one_mul _

/-- Aggregate `L`-smoothness (`lem:smooth-b`):
`‖aggSaddleGrad gx gy vz - aggSaddleGrad gx gy vz'‖ ≤ L * ‖vz - vz'‖`. -/
theorem aggSaddleGrad_lipschitz (h : IsComponentSmooth L f gx gy)
    (vz vz' : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    ‖aggSaddleGrad gx gy vz - aggSaddleGrad gx gy vz'‖ ≤ L * ‖vz - vz'‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg h.nonneg (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := h.localSaddleGrad_lipschitz i (vz i) (vz' i)
  simpa [aggSaddleGrad_apply, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hi 2

theorem hasLipschitzGrad_localObjective (h : IsComponentSmooth L f gx gy) (i : Fin m) :
    TauCeti.HasLipschitzGrad L
      (fun z : ZPoint E₁ E₂ ↦ localObjective f i (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2
        (localPartialGradX gx i (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          localPartialGradY gy i (WithLp.ofLp z).1 (WithLp.ofLp z).2)) := by
  refine ⟨h.nonneg, fun z ↦ ?_, fun z z' ↦ ?_⟩
  · have hsum : HasFDerivAt
        (fun w : ZPoint E₁ E₂ ↦ ∑ j : Fin n, f i j (WithLp.ofLp w).1 (WithLp.ofLp w).2)
        (∑ j : Fin n, innerSL ℝ (WithLp.toLp 2
          (gx i j (WithLp.ofLp z).1 (WithLp.ofLp z).2,
            gy i j (WithLp.ofLp z).1 (WithLp.ofLp z).2))) z :=
      HasFDerivAt.fun_sum fun j _ ↦ (h.hasLipschitzGrad i j).hasFDerivAt z
    refine (hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp [localPartialGradX_apply, localPartialGradY_apply, WithLp.prod_inner_apply,
      Finset.sum_add_distrib, mul_add, real_inner_smul_left, sum_inner]
  · rw [← norm_saddleGradOp_sub_eq (localPartialGradX gx i) (localPartialGradY gy i)]
    exact h.localSaddleGrad_lipschitz i z z'

theorem hasLipschitzGrad_globalObjective (h : IsComponentSmooth L f gx gy) :
    TauCeti.HasLipschitzGrad L
      (fun z : ZPoint E₁ E₂ ↦ globalObjective f (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2
        (globalPartialGradX gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          globalPartialGradY gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)) := by
  refine ⟨h.nonneg, fun z ↦ ?_, fun z z' ↦ ?_⟩
  · have hsum : HasFDerivAt
        (fun w : ZPoint E₁ E₂ ↦ ∑ i : Fin m, localObjective f i (WithLp.ofLp w).1 (WithLp.ofLp w).2)
        (∑ i : Fin m, innerSL ℝ (WithLp.toLp 2
          (localPartialGradX gx i (WithLp.ofLp z).1 (WithLp.ofLp z).2,
            localPartialGradY gy i (WithLp.ofLp z).1 (WithLp.ofLp z).2))) z :=
      HasFDerivAt.fun_sum fun i _ ↦ (h.hasLipschitzGrad_localObjective i).hasFDerivAt z
    refine (hsum.const_smul (m : ℝ)⁻¹).congr_fderiv ?_
    ext v
    simp [globalPartialGradX_apply, globalPartialGradY_apply, WithLp.prod_inner_apply,
      Finset.sum_add_distrib, mul_add, real_inner_smul_left, sum_inner]
  · rw [← norm_saddleGradOp_sub_eq (globalPartialGradX gx) (globalPartialGradY gy)]
    exact h.globalSaddleGrad_lipschitz z z'

end IsComponentSmooth

end SmoothAssumption

section ConvexityAssumptions

section CC

variable {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
  [AddCommMonoid E₂] [Module ℝ E₂] {m n : ℕ}

/-- Global convex-concave assumption (`asm:cc`): `globalObjective f` is convex in `x` on `Set.univ`
and concave in `y` on `Set.univ`. -/
def IsGlobalConvexConcave (f : Fin m → Fin n → E₁ → E₂ → ℝ) : Prop :=
  (∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ globalObjective f x y)) ∧
    (∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ globalObjective f x y))

theorem isGlobalConvexConcave_def (f : Fin m → Fin n → E₁ → E₂ → ℝ) :
    IsGlobalConvexConcave f =
      ((∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ globalObjective f x y)) ∧
        (∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ globalObjective f x y))) := by rfl

theorem isGlobalConvexConcave_iff {f : Fin m → Fin n → E₁ → E₂ → ℝ} :
    IsGlobalConvexConcave f ↔
      (∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ globalObjective f x y)) ∧
        (∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ globalObjective f x y)) := by exact Iff.rfl

end CC

/-- First-order supporting-hyperplane characterization of `IsGlobalConvexConcave` (`asm:cc`,
`main.tex:166-171`). -/
theorem isGlobalConvexConcave_iff_firstOrder {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ} {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} (hsmooth : IsComponentSmooth L f gx gy) :
    IsGlobalConvexConcave f ↔
      (∀ y x x', globalObjective f x y + ⟪globalPartialGradX gx x y, x' - x⟫_ℝ ≤
          globalObjective f x' y) ∧
        (∀ x y y', globalObjective f x y' ≤
          globalObjective f x y + ⟪globalPartialGradY gy x y, y' - y⟫_ℝ) := by
  have hg := hsmooth.hasPartialGrads_globalObjective
  rw [isGlobalConvexConcave_iff]
  refine ⟨fun ⟨hcx, hcy⟩ ↦ ⟨fun y x x' ↦ ?_, fun x y y' ↦ ?_⟩,
    fun ⟨hfst, hsnd⟩ ↦ ⟨fun y ↦ ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩,
      fun x ↦ ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩⟩⟩
  · have hsc : StrongConvexOn Set.univ 0 (fun u ↦ globalObjective f u y) :=
      strongConvexOn_zero.mpr (hcx y)
    have hle := hsc.add_add_le_of_hasFDerivWithinAt (Set.mem_univ x) (Set.mem_univ x')
      (hg.fst x y).hasFDerivWithinAt
    simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using hle
  · have hsc : StrongConcaveOn Set.univ 0 (fun v ↦ globalObjective f x v) :=
      strongConcaveOn_zero.mpr (hcy x)
    have hneg : StrongConvexOn Set.univ 0 (fun v ↦ -globalObjective f x v) :=
      UniformConcaveOn.neg hsc
    have hle := hneg.add_add_le_of_hasFDerivWithinAt (Set.mem_univ y) (Set.mem_univ y')
      (hg.snd x y).neg.hasFDerivWithinAt
    simp only [neg_apply, innerSL_apply_apply, zero_div, zero_mul, add_zero] at hle
    linarith
  · set z : E₁ := a • x₁ + b • x₂
    have hsum : a • (x₁ - z) + b • (x₂ - z) = 0 := by
      obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
      simp only [z]; module
    have hinner : a * ⟪globalPartialGradX gx z y, x₁ - z⟫_ℝ +
        b * ⟪globalPartialGradX gx z y, x₂ - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hsum,
        inner_zero_right]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hfst y z x₁) ha)
      (mul_le_mul_of_nonneg_left (hfst y z x₂) hb)
    have hfz : (a + b) * globalObjective f z y = globalObjective f z y := by rw [hab, one_mul]
    simp only [smul_eq_mul]; linarith
  · set w : E₂ := a • y₁ + b • y₂
    have hsum : a • (y₁ - w) + b • (y₂ - w) = 0 := by
      obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
      simp only [w]; module
    have hinner : a * ⟪globalPartialGradY gy x w, y₁ - w⟫_ℝ +
        b * ⟪globalPartialGradY gy x w, y₂ - w⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hsum,
        inner_zero_right]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hsnd x w y₁) ha)
      (mul_le_mul_of_nonneg_left (hsnd x w y₂) hb)
    have hfw : (a + b) * globalObjective f x w = globalObjective f x w := by rw [hab, one_mul]
    simp only [smul_eq_mul]; linarith

section SCSC

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m n : ℕ}

/-- Global `μ`-strongly convex-concave assumption (`asm:scsc`): `0 < μ` and `globalObjective f` is
`μ`-strongly convex in `x` and `μ`-strongly concave in `y` on `Set.univ`. -/
def IsGlobalStronglyConvexConcave (μ : ℝ) (f : Fin m → Fin n → E₁ → E₂ → ℝ) : Prop :=
  0 < μ ∧ (∀ y : E₂, StrongConvexOn Set.univ μ (fun x ↦ globalObjective f x y)) ∧
    (∀ x : E₁, StrongConcaveOn Set.univ μ (fun y ↦ globalObjective f x y))

theorem isGlobalStronglyConvexConcave_def (μ : ℝ) (f : Fin m → Fin n → E₁ → E₂ → ℝ) :
    IsGlobalStronglyConvexConcave μ f =
      (0 < μ ∧ (∀ y : E₂, StrongConvexOn Set.univ μ (fun x ↦ globalObjective f x y)) ∧
        (∀ x : E₁, StrongConcaveOn Set.univ μ (fun y ↦ globalObjective f x y))) := by rfl

theorem isGlobalStronglyConvexConcave_iff {μ : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ} :
    IsGlobalStronglyConvexConcave μ f ↔
      0 < μ ∧ (∀ y : E₂, StrongConvexOn Set.univ μ (fun x ↦ globalObjective f x y)) ∧
        (∀ x : E₁, StrongConcaveOn Set.univ μ (fun y ↦ globalObjective f x y)) := by exact Iff.rfl

theorem IsGlobalStronglyConvexConcave.pos {μ : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    (h : IsGlobalStronglyConvexConcave μ f) : 0 < μ := h.1

theorem IsGlobalStronglyConvexConcave.isGlobalConvexConcave {μ : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} (h : IsGlobalStronglyConvexConcave μ f) :
    IsGlobalConvexConcave f := by
  have hμ : 0 ≤ μ := h.1.le
  exact ⟨fun y ↦ (h.2.1 y).convexOn fun _ ↦ by positivity,
    fun x ↦ (h.2.2 x).concaveOn fun _ ↦ by positivity⟩

end SCSC

/-- Quadratic perturbation equivalence (`asm:scsc`, `main.tex:174-177`): for `0 < μ`,
`IsGlobalStronglyConvexConcave μ f` holds iff
`(x, y) ↦ globalObjective f x y - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2` is convex-concave. -/
theorem isGlobalStronglyConvexConcave_iff_perturb {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} :
    IsGlobalStronglyConvexConcave μ f ↔
      (∀ y : E₂, ConvexOn ℝ Set.univ
          (fun x ↦ globalObjective f x y - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2)) ∧
        (∀ x : E₁, ConcaveOn ℝ Set.univ
          (fun y ↦ globalObjective f x y - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2)) := by
  rw [isGlobalStronglyConvexConcave_iff]
  have hiff :
      ((∀ y : E₂, StrongConvexOn Set.univ μ (fun x ↦ globalObjective f x y)) ∧
          (∀ x : E₁, StrongConcaveOn Set.univ μ (fun y ↦ globalObjective f x y))) ↔
        (∀ y : E₂, ConvexOn ℝ Set.univ
            (fun x ↦ globalObjective f x y - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2)) ∧
          (∀ x : E₁, ConcaveOn ℝ Set.univ
            (fun y ↦ globalObjective f x y - (μ / 2) * ‖x‖ ^ 2 + (μ / 2) * ‖y‖ ^ 2)) := by
    refine and_congr (forall_congr' fun y ↦ ?_) (forall_congr' fun x ↦ ?_)
    · rw [strongConvexOn_iff_convex]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact (h.add (convexOn_const ((μ / 2) * ‖y‖ ^ 2) h.1)).congr fun _ _ ↦ by
          simp only [Pi.add_apply]
      · exact (h.add (convexOn_const (-((μ / 2) * ‖y‖ ^ 2)) h.1)).congr fun _ _ ↦ by
          simp only [Pi.add_apply]; ring
    · rw [strongConcaveOn_iff_convex]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · exact (h.add (concaveOn_const (-((μ / 2) * ‖x‖ ^ 2)) h.1)).congr fun _ _ ↦ by
          simp only [Pi.add_apply]; ring
      · exact (h.add (concaveOn_const ((μ / 2) * ‖x‖ ^ 2) h.1)).congr fun _ _ ↦ by
          simp only [Pi.add_apply]; ring
  exact ⟨fun ⟨_, h⟩ ↦ hiff.mp h, fun h ↦ ⟨hμ, hiff.mpr h⟩⟩

/-- Strong monotonicity of `globalSaddleGrad` (`lem:mm`, repaired squared form). -/
theorem lem_mm_strongly_monotone {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ} {μ L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsc : IsGlobalStronglyConvexConcave μ f) (hsmooth : IsComponentSmooth L f gx gy)
    (z z' : ZPoint E₁ E₂) :
    μ * ‖z - z'‖ ^ 2 ≤ ⟪globalSaddleGrad gx gy z - globalSaddleGrad gx gy z', z - z'⟫_ℝ := by
  have hg := hsmooth.hasPartialGrads_globalObjective
  rw [globalSaddleGrad_def]
  exact Optimization.mul_norm_sq_le_inner_saddleGradOp_sub hsc.2.1 hsc.2.2 hg.fst hg.snd z z'

/-- Monotonicity of `globalSaddleGrad` under `IsGlobalConvexConcave` (`lem:mm`, CC case). -/
theorem lem_mm_monotone {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ} {L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hcc : IsGlobalConvexConcave f) (hsmooth : IsComponentSmooth L f gx gy)
    (z z' : ZPoint E₁ E₂) :
    0 ≤ ⟪globalSaddleGrad gx gy z - globalSaddleGrad gx gy z', z - z'⟫_ℝ := by
  have hg := hsmooth.hasPartialGrads_globalObjective
  rw [globalSaddleGrad_def]
  exact Optimization.isMonotoneOperatorOn_saddleGradOp (X := Set.univ) (Y := Set.univ)
    (fun y _ ↦ hcc.1 y) (fun x _ ↦ hcc.2 x) (fun x _ y _ ↦ hg.fst x y) (fun x _ y _ ↦ hg.snd x y)
    z ⟨Set.mem_univ _, Set.mem_univ _⟩ z' ⟨Set.mem_univ _, Set.mem_univ _⟩

/-- Conditioning bound `μ ≤ L` on nontrivial product spaces (`0 < m`, `0 < n`). -/
theorem IsGlobalStronglyConvexConcave.mu_le_L {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    [Nontrivial (ZPoint E₁ E₂)] {m n : ℕ} (_hm : 0 < m) (_hn : 0 < n) {μ L : ℝ}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsc : IsGlobalStronglyConvexConcave μ f) (hsmooth : IsComponentSmooth L f gx gy) :
    μ ≤ L := by
  obtain ⟨z, hz⟩ := exists_ne (0 : ZPoint E₁ E₂)
  have hm := lem_mm_strongly_monotone hsc hsmooth z 0
  have hlip := hsmooth.globalSaddleGrad_lipschitz z 0
  have hcs :=
    (real_inner_le_norm (globalSaddleGrad gx gy z - globalSaddleGrad gx gy 0) (z - 0)).trans
      (mul_le_mul_of_nonneg_right hlip (norm_nonneg (z - 0)))
  have hz_pos : 0 < ‖z - 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))
  nlinarith

private lemma existsUnique_saddlePoint_on_closed_convex {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {m n : ℕ} {μ L : ℝ} {X : Set E₁} {Y : Set E₂}
    (hXne : X.Nonempty) (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    (hYne : Y.Nonempty) (hYcl : IsClosed Y) (hYconv : Convex ℝ Y)
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsc : IsGlobalStronglyConvexConcave μ f) (hsmooth : IsComponentSmooth L f gx gy) :
    ∃! p : E₁ × E₂, p.1 ∈ X ∧ p.2 ∈ Y ∧ IsSaddlePointOn X Y (globalObjective f) p.1 p.2 := by
  have hg := hsmooth.hasPartialGrads_globalObjective
  have hcc := hsc.isGlobalConvexConcave
  have hconvX : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ globalObjective f x y) :=
    fun y _ ↦ (hcc.1 y).subset (Set.subset_univ X) hXconv
  have hconcY : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ globalObjective f x y) :=
    fun x _ ↦ (hcc.2 x).subset (Set.subset_univ Y) hYconv
  by_cases hpair : ∃ z₁ ∈ Optimization.prodSetLp X Y, ∃ z₂ ∈ Optimization.prodSetLp X Y, z₁ ≠ z₂
  · obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := hpair
    have hμL : μ ≤ L := by
      have hm := lem_mm_strongly_monotone hsc hsmooth z₁ z₂
      have hlip := hsmooth.globalSaddleGrad_lipschitz z₁ z₂
      have hcs :=
        (real_inner_le_norm (globalSaddleGrad gx gy z₁ - globalSaddleGrad gx gy z₂)
          (z₁ - z₂)).trans (mul_le_mul_of_nonneg_right hlip (norm_nonneg (z₁ - z₂)))
      have hz_pos : 0 < ‖z₁ - z₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      nlinarith
    have hstrong : GameTheory.IsStronglyMonotoneOperatorOn (Optimization.prodSetLp X Y) μ
        (globalSaddleGrad gx gy) := by
      rw [GameTheory.isStronglyMonotoneOperatorOn_iff]
      intro u _ v _
      exact lem_mm_strongly_monotone hsc hsmooth u v
    obtain ⟨zStar, hzStar, huniq⟩ :=
      GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
        (Optimization.nonempty_prodSetLp hXne hYne)
        (Optimization.isComplete_prodSetLp hXcl.isComplete hYcl.isComplete)
        (Optimization.convex_prodSetLp hXconv hYconv) hsc.pos hμL hstrong
        (fun u _ v _ ↦ hsmooth.globalSaddleGrad_lipschitz u v)
    have hmem : zStar ∈ Optimization.prodSetLp X Y := hzStar.1
    have hsaddle : IsSaddlePointOn X Y (globalObjective f) zStar.fst zStar.snd :=
      (Optimization.isSaddlePointOn_iff_isVariationalInequalitySol hXconv hYconv hmem.1 hmem.2
        hconvX hconcY (hg.fst zStar.fst zStar.snd) (hg.snd zStar.fst zStar.snd)).mpr
        (by simpa [globalSaddleGrad_def] using hzStar)
    refine ⟨(zStar.fst, zStar.snd), ⟨hmem.1, hmem.2, hsaddle⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨hx', hy', hs'⟩
    have hvi' : GameTheory.IsVariationalInequalitySol (Optimization.prodSetLp X Y)
        (globalSaddleGrad gx gy) (WithLp.toLp 2 (x', y')) := by
      rw [globalSaddleGrad_def]
      exact (Optimization.isSaddlePointOn_iff_isVariationalInequalitySol hXconv hYconv hx' hy'
        hconvX hconcY (hg.fst x' y') (hg.snd x' y')).mp hs'
    exact congrArg WithLp.ofLp (huniq _ hvi')
  · push Not at hpair
    obtain ⟨x₀, hx₀⟩ := hXne
    obtain ⟨y₀, hy₀⟩ := hYne
    have huniq_xy : ∀ x ∈ X, ∀ y ∈ Y, (x, y) = (x₀, y₀) := fun x hx y hy ↦
      congrArg WithLp.ofLp
        (hpair (WithLp.toLp 2 (x, y)) ⟨hx, hy⟩ (WithLp.toLp 2 (x₀, y₀)) ⟨hx₀, hy₀⟩)
    refine ⟨(x₀, y₀), ⟨hx₀, hy₀, fun x hx y hy ↦ ?_⟩,
      fun p ⟨hp₁, hp₂, _⟩ ↦ huniq_xy p.1 hp₁ p.2 hp₂⟩
    have hx_eq : x = x₀ := congrArg Prod.fst (huniq_xy x hx y₀ hy₀)
    have hy_eq : y = y₀ := congrArg Prod.snd (huniq_xy x₀ hx₀ y hy)
    dsimp only
    rw [hx_eq, hy_eq]

/-- Existence and uniqueness of a global saddle point under `IsGlobalStronglyConvexConcave` and
`IsComponentSmooth` on Hilbert spaces `E₁, E₂`. -/
theorem IsGlobalStronglyConvexConcave.existsUnique_saddlePoint_univ {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {m n : ℕ} {μ L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsc : IsGlobalStronglyConvexConcave μ f) (hsmooth : IsComponentSmooth L f gx gy) :
    ∃! p : E₁ × E₂, p.1 ∈ (Set.univ : Set E₁) ∧ p.2 ∈ (Set.univ : Set E₂) ∧
      IsSaddlePointOn Set.univ Set.univ (globalObjective f) p.1 p.2 :=
  existsUnique_saddlePoint_on_closed_convex Set.univ_nonempty isClosed_univ convex_univ
    Set.univ_nonempty isClosed_univ convex_univ hsc hsmooth

end ConvexityAssumptions

section DomainAssumption

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Compact convex constraint domain assumption (`asm:constrained`): `X ⊆ E₁` and `Y ⊆ E₂` are
nonempty, compact, and convex with joint `L²`-diameter at most `D ≥ 0`. -/
def IsCompactConvexDomain (D : ℝ) (X : Set E₁) (Y : Set E₂) : Prop :=
  X.Nonempty ∧ Y.Nonempty ∧ IsCompact X ∧ IsCompact Y ∧ Convex ℝ X ∧ Convex ℝ Y ∧ 0 ≤ D ∧
    ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, ‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 ≤ D ^ 2

theorem isCompactConvexDomain_def (D : ℝ) (X : Set E₁) (Y : Set E₂) :
    IsCompactConvexDomain D X Y =
      (X.Nonempty ∧ Y.Nonempty ∧ IsCompact X ∧ IsCompact Y ∧ Convex ℝ X ∧ Convex ℝ Y ∧ 0 ≤ D ∧
        ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, ‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 ≤ D ^ 2) := by rfl

theorem isCompactConvexDomain_iff {D : ℝ} {X : Set E₁} {Y : Set E₂} :
    IsCompactConvexDomain D X Y ↔
      X.Nonempty ∧ Y.Nonempty ∧ IsCompact X ∧ IsCompact Y ∧ Convex ℝ X ∧ Convex ℝ Y ∧ 0 ≤ D ∧
        ∀ x ∈ X, ∀ x' ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, ‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 ≤ D ^ 2 := by
  exact Iff.rfl

namespace IsCompactConvexDomain

variable {D : ℝ} {X : Set E₁} {Y : Set E₂}

theorem nonempty_fst (h : IsCompactConvexDomain D X Y) : X.Nonempty := h.1
theorem nonempty_snd (h : IsCompactConvexDomain D X Y) : Y.Nonempty := h.2.1
theorem isCompact_fst (h : IsCompactConvexDomain D X Y) : IsCompact X := h.2.2.1
theorem isCompact_snd (h : IsCompactConvexDomain D X Y) : IsCompact Y := h.2.2.2.1
theorem convex_fst (h : IsCompactConvexDomain D X Y) : Convex ℝ X := h.2.2.2.2.1
theorem convex_snd (h : IsCompactConvexDomain D X Y) : Convex ℝ Y := h.2.2.2.2.2.1
theorem nonneg (h : IsCompactConvexDomain D X Y) : 0 ≤ D := h.2.2.2.2.2.2.1

theorem diam_sq_le (h : IsCompactConvexDomain D X Y) {x x' : E₁} {y y' : E₂}
    (hx : x ∈ X) (hx' : x' ∈ X) (hy : y ∈ Y) (hy' : y' ∈ Y) :
    ‖x - x'‖ ^ 2 + ‖y - y'‖ ^ 2 ≤ D ^ 2 :=
  h.2.2.2.2.2.2.2 x hx x' hx' y hy y' hy'

theorem nonempty_prodSetLp (h : IsCompactConvexDomain D X Y) :
    (Optimization.prodSetLp X Y).Nonempty :=
  Optimization.nonempty_prodSetLp h.nonempty_fst h.nonempty_snd

theorem isCompact_prodSetLp (h : IsCompactConvexDomain D X Y) :
    IsCompact (Optimization.prodSetLp X Y) := by
  have heq : Optimization.prodSetLp X Y = (WithLp.homeomorphProd 2 E₁ E₂) ⁻¹' (X ×ˢ Y) := rfl
  rw [heq, (WithLp.homeomorphProd 2 E₁ E₂).isCompact_preimage]
  exact h.isCompact_fst.prod h.isCompact_snd

theorem isComplete_prodSetLp (h : IsCompactConvexDomain D X Y) :
    IsComplete (Optimization.prodSetLp X Y) :=
  Optimization.isComplete_prodSetLp h.isCompact_fst.isComplete h.isCompact_snd.isComplete

theorem convex_prodSetLp (h : IsCompactConvexDomain D X Y) :
    Convex ℝ (Optimization.prodSetLp X Y) :=
  Optimization.convex_prodSetLp h.convex_fst h.convex_snd

/-- Diameter bound `‖z - z'‖ ≤ D` for all `z, z' ∈ Optimization.prodSetLp X Y`. -/
theorem prod_diam_le (h : IsCompactConvexDomain D X Y) {z z' : ZPoint E₁ E₂}
    (hz : z ∈ Optimization.prodSetLp X Y) (hz' : z' ∈ Optimization.prodSetLp X Y) :
    ‖z - z'‖ ≤ D := by
  rw [Optimization.mem_prodSetLp_iff] at hz hz'
  refine le_of_sq_le_sq ?_ h.nonneg
  rw [WithLp.prod_norm_sq_eq_of_L2]
  exact h.diam_sq_le hz.1 hz'.1 hz.2 hz'.2

end IsCompactConvexDomain

end DomainAssumption

/-- Existence and uniqueness of a constrained saddle point under `IsGlobalStronglyConvexConcave`,
`IsComponentSmooth`, and `IsCompactConvexDomain` on Hilbert spaces `E₁, E₂`. -/
theorem IsGlobalStronglyConvexConcave.existsUnique_saddlePoint_domain {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {m n : ℕ} {μ L D : ℝ} {X : Set E₁} {Y : Set E₂}
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hsc : IsGlobalStronglyConvexConcave μ f) (hsmooth : IsComponentSmooth L f gx gy)
    (hdom : IsCompactConvexDomain D X Y) :
    ∃! p : E₁ × E₂, p.1 ∈ X ∧ p.2 ∈ Y ∧ IsSaddlePointOn X Y (globalObjective f) p.1 p.2 :=
  existsUnique_saddlePoint_on_closed_convex hdom.nonempty_fst hdom.isCompact_fst.isClosed
    hdom.convex_fst hdom.nonempty_snd hdom.isCompact_snd.isClosed hdom.convex_snd hsc hsmooth

end Assumptions

/-! ### 3. Projections, Foundational Paper Lemmas, Errata, and Non-Vacuity Witnesses -/

section ProjectionsAndLemmas

section Projections

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Euclidean metric projection `\mathcal{P}_{\mathcal{Z}}` onto a nonempty complete convex set
`Z ⊆ ZPoint E₁ E₂`. -/
noncomputable def projZ (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty) (hZcomp : IsComplete Z)
    (hZconv : Convex ℝ Z) (z : ZPoint E₁ E₂) : ZPoint E₁ E₂ :=
  GameTheory.hilbertProjection Z hZne hZcomp hZconv z

theorem projZ_def (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty) (hZcomp : IsComplete Z)
    (hZconv : Convex ℝ Z) :
    projZ Z hZne hZcomp hZconv = GameTheory.hilbertProjection Z hZne hZcomp hZconv := by rfl

theorem projZ_mem (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty) (hZcomp : IsComplete Z)
    (hZconv : Convex ℝ Z) (z : ZPoint E₁ E₂) :
    projZ Z hZne hZcomp hZconv z ∈ Z :=
  GameTheory.hilbertProjection_mem Z hZne hZcomp hZconv z

@[simp]
theorem projZ_eq_self {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z)
    (hZconv : Convex ℝ Z) {z : ZPoint E₁ E₂} (hz : z ∈ Z) :
    projZ Z hZne hZcomp hZconv z = z :=
  GameTheory.hilbertProjection_eq_self hZne hZcomp hZconv hz

theorem projZ_lipschitz (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty) (hZcomp : IsComplete Z)
    (hZconv : Convex ℝ Z) :
    LipschitzWith 1 (projZ Z hZne hZcomp hZconv) :=
  GameTheory.lipschitzWith_one_hilbertProjection Z hZne hZcomp hZconv

theorem norm_projZ_sub_le (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z) (u v : ZPoint E₁ E₂) :
    ‖projZ Z hZne hZcomp hZconv u - projZ Z hZne hZcomp hZconv v‖ ≤ ‖u - v‖ := by
  simpa [dist_eq_norm] using (projZ_lipschitz Z hZne hZcomp hZconv).dist_le_mul u v

/-- Aggregate coordinatewise metric projection `\mathcal{P}_{\bm{\mathcal{Z}}}` on
`PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂`. -/
noncomputable def projAgg {m : ℕ} (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂ :=
  WithLp.toLp 2 fun i ↦ projZ Z hZne hZcomp hZconv (vz i)

theorem projAgg_def {m : ℕ} (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    projAgg Z hZne hZcomp hZconv vz =
      WithLp.toLp 2 fun i ↦ projZ Z hZne hZcomp hZconv (vz i) := by rfl

@[simp, grind =]
theorem projAgg_apply {m : ℕ} (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) (i : Fin m) :
    projAgg Z hZne hZcomp hZconv vz i = projZ Z hZne hZcomp hZconv (vz i) := by rfl

theorem projAgg_mem {m : ℕ} (Z : Set (ZPoint E₁ E₂)) (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) (i : Fin m) :
    projAgg Z hZne hZcomp hZconv vz i ∈ Z :=
  projZ_mem Z hZne hZcomp hZconv (vz i)

theorem agentMean_projAgg_mem {m : ℕ} (hm : 0 < m) (Z : Set (ZPoint E₁ E₂))
    (hZne : Z.Nonempty) (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    Matrix.agentMean (projAgg Z hZne hZcomp hZconv vz) ∈ Z :=
  agentMean_mem_of_mem hm hZconv (projAgg_mem Z hZne hZcomp hZconv vz)

end Projections

section VariationalAndProjectionLemmas

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] {m n : ℕ}

/-- First-order variational inequality optimality for a feasible saddle point of
`globalObjective f` on convex `X × Y` (`lem:optimal`). -/
theorem lem_optimal {L : ℝ} {X : Set E₁} {Y : Set E₂} (hX : Convex ℝ X) (hY : Convex ℝ Y)
    {f : Fin m → Fin n → E₁ → E₂ → ℝ} {gx : Fin m → Fin n → E₁ → E₂ → E₁}
    {gy : Fin m → Fin n → E₁ → E₂ → E₂} {zStar : ZPoint E₁ E₂}
    (hzStar : zStar ∈ Optimization.prodSetLp X Y)
    (hsaddle : IsSaddlePointOn X Y (globalObjective f)
      (WithLp.ofLp zStar).1 (WithLp.ofLp zStar).2)
    (hsmooth : IsComponentSmooth L f gx gy) {z : ZPoint E₁ E₂}
    (hz : z ∈ Optimization.prodSetLp X Y) :
    0 ≤ ⟪globalSaddleGrad gx gy zStar, z - zStar⟫_ℝ := by
  have hg := hsmooth.hasPartialGrads_globalObjective
  have hdx_neg : HasFDerivAt (fun x ↦ -globalObjective f x zStar.snd)
      (innerSL ℝ (-globalPartialGradX gx zStar.fst zStar.snd)) zStar.fst := by
    convert (hg.fst zStar.fst zStar.snd).neg using 1; ext v; simp
  have hx := Optimization.inner_sub_nonpos_of_isMaxOn hX
    (fun x hx' ↦ neg_le_neg (hsaddle x hx' zStar.snd hzStar.2)) hzStar.1 hdx_neg z.fst hz.1
  have hy := Optimization.inner_sub_nonpos_of_isMaxOn hY
    (fun y hy' ↦ hsaddle zStar.fst hzStar.1 y hy') hzStar.2 (hg.snd zStar.fst zStar.snd) z.snd hz.2
  rw [globalSaddleGrad_apply, WithLp.prod_inner_apply]
  change 0 ≤ ⟪(Optimization.saddleGradOp _ _ zStar).fst, (z - zStar).fst⟫_ℝ +
    ⟪(Optimization.saddleGradOp _ _ zStar).snd, (z - zStar).snd⟫_ℝ
  rw [Optimization.saddleGradOp_fst, Optimization.saddleGradOp_snd, WithLp.sub_fst,
    WithLp.sub_snd, inner_neg_left]
  rw [inner_neg_left] at hx
  have hx_nn : 0 ≤ ⟪globalPartialGradX gx zStar.fst zStar.snd, z.fst - zStar.fst⟫_ℝ := by
    change -⟪globalPartialGradX gx zStar.fst zStar.snd, z.fst - zStar.fst⟫_ℝ ≤ 0 at hx; linarith
  have hy_np : ⟪globalPartialGradY gy zStar.fst zStar.snd, z.snd - zStar.snd⟫_ℝ ≤ 0 := hy
  change 0 ≤ ⟪globalPartialGradX gx zStar.fst zStar.snd, z.fst - zStar.fst⟫_ℝ +
    -⟪globalPartialGradY gy zStar.fst zStar.snd, z.snd - zStar.snd⟫_ℝ
  linarith

/-- Linearization saddle-gap bound for `globalObjective f` under `IsGlobalConvexConcave`. -/
theorem saddleGap_le_inner_globalSaddleGrad {L : ℝ} {f : Fin m → Fin n → E₁ → E₂ → ℝ}
    {gx : Fin m → Fin n → E₁ → E₂ → E₁} {gy : Fin m → Fin n → E₁ → E₂ → E₂}
    (hcc : IsGlobalConvexConcave f) (hsmooth : IsComponentSmooth L f gx gy)
    (x xStar : E₁) (y yStar : E₂) :
    globalObjective f x yStar - globalObjective f xStar y ≤
      ⟪globalSaddleGrad gx gy (WithLp.toLp 2 (x, y)),
        WithLp.toLp 2 (x, y) - WithLp.toLp 2 (xStar, yStar)⟫_ℝ := by
  have hg := hsmooth.hasPartialGrads_globalObjective
  rw [globalSaddleGrad_apply, real_inner_comm]
  exact Optimization.saddle_gap_le_inner_saddleGradOp (X := Set.univ) (Y := Set.univ)
    (z := WithLp.toLp 2 (x, y)) (w := WithLp.toLp 2 (xStar, yStar))
    ⟨Set.mem_univ _, Set.mem_univ _⟩ ⟨Set.mem_univ _, Set.mem_univ _⟩
    (hcc.1 y) (hcc.2 x) (hg.fst x y) (hg.snd x y)

/-- Variational inequality characterization of `projZ` (`lem:proj`): for all `v ∈ Z`,
`⟪projZ Z ... u - u, projZ Z ... u - v⟫_ℝ ≤ 0`. -/
theorem lem_proj {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty) (hZcomp : IsComplete Z)
    (hZconv : Convex ℝ Z) (u : ZPoint E₁ E₂) {v : ZPoint E₁ E₂} (hv : v ∈ Z) :
    ⟪projZ Z hZne hZcomp hZconv u - u, projZ Z hZne hZcomp hZconv u - v⟫_ℝ ≤ 0 := by
  rw [projZ_def, ← inner_neg_neg, neg_sub, neg_sub]
  exact GameTheory.inner_hilbertProjection_le_zero hZne hZcomp hZconv u hv

/-- Projected consensus stability (`lem:proj-dc`):
`‖replicateLp (projZ Z ... (agentMean u)) - replicateLp (agentMean (projAgg Z ... u))‖ ≤
‖u - replicateLp (agentMean u)‖`. -/
theorem lem_proj_dc {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (u : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    ‖replicateLp (ι := Fin m) (projZ Z hZne hZcomp hZconv (Matrix.agentMean u)) -
        replicateLp (ι := Fin m) (Matrix.agentMean (projAgg Z hZne hZcomp hZconv u))‖ ≤
      ‖u - replicateLp (Matrix.agentMean u)‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : ‖replicateLp (ι := Fin 0) (projZ Z hZne hZcomp hZconv (Matrix.agentMean u)) -
        replicateLp (ι := Fin 0) (Matrix.agentMean (projAgg Z hZne hZcomp hZconv u))‖ = 0 := by
      rw [← sq_eq_zero_iff, PiLp.norm_sq_eq_of_L2]; simp
    rw [h0]; exact norm_nonneg _
  · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [← replicateLp_sub, norm_replicateLp_sq, Fintype.card_fin]
    have hdiff : projZ Z hZne hZcomp hZconv (Matrix.agentMean u) -
          Matrix.agentMean (projAgg Z hZne hZcomp hZconv u) =
        (m : ℝ)⁻¹ • ∑ i : Fin m,
          (projZ Z hZne hZcomp hZconv (Matrix.agentMean u) -
            projZ Z hZne hZcomp hZconv (u i)) := by
      rw [Matrix.agentMean_def (projAgg Z hZne hZcomp hZconv u), Fintype.card_fin]
      simp only [projAgg_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hm_pos.ne', one_smul]
    rw [hdiff]
    calc (m : ℝ) * ‖(m : ℝ)⁻¹ • ∑ i : Fin m,
            (projZ Z hZne hZcomp hZconv (Matrix.agentMean u) -
              projZ Z hZne hZcomp hZconv (u i))‖ ^ 2
        ≤ (m : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m,
            ‖projZ Z hZne hZcomp hZconv (Matrix.agentMean u) -
              projZ Z hZne hZcomp hZconv (u i)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (lem_norm _) hm_pos.le
      _ = ∑ i : Fin m,
            ‖projZ Z hZne hZcomp hZconv (Matrix.agentMean u) -
              projZ Z hZne hZcomp hZconv (u i)‖ ^ 2 := by field_simp [hm_pos.ne']
      _ ≤ ∑ i : Fin m, ‖Matrix.agentMean u - u i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
            (norm_projZ_sub_le Z hZne hZcomp hZconv (Matrix.agentMean u) (u i)) 2
      _ = ‖u - replicateLp (Matrix.agentMean u)‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [norm_sub_rev]

/-- Mean-space form of `lem_proj_dc` for `0 < m`. -/
theorem lem_proj_dc_mean (hm : 0 < m) {Z : Set (ZPoint E₁ E₂)} (hZne : Z.Nonempty)
    (hZcomp : IsComplete Z) (hZconv : Convex ℝ Z)
    (u : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂) :
    ‖projZ Z hZne hZcomp hZconv (Matrix.agentMean u) -
        Matrix.agentMean (projAgg Z hZne hZcomp hZconv u)‖ ≤
      (Real.sqrt m)⁻¹ * ‖u - replicateLp (Matrix.agentMean u)‖ := by
  have hpos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hle := lem_proj_dc hZne hZcomp hZconv u
  rw [← replicateLp_sub, norm_replicateLp, Fintype.card_fin, ← le_div_iff₀' hpos,
    div_eq_inv_mul] at hle
  exact hle

/-- Uniform diameter bound on centered projected vectors: whenever every coordinate of `vz` lies in
`Z = prodSetLp X Y` under `IsCompactConvexDomain D X Y`,
`‖vz - replicateLp (agentMean vz)‖ ≤ √m * D`. -/
theorem norm_sub_replicateLp_agentMean_le_sqrt_mul_diam (hm : 0 < m) {D : ℝ}
    {X : Set E₁} {Y : Set E₂} (hdom : IsCompactConvexDomain D X Y)
    {vz : PiLp 2 fun _ : Fin m ↦ ZPoint E₁ E₂}
    (hvz : ∀ i : Fin m, vz i ∈ Optimization.prodSetLp X Y) :
    ‖vz - replicateLp (Matrix.agentMean vz)‖ ≤ Real.sqrt m * D := by
  have hmean : Matrix.agentMean vz ∈ Optimization.prodSetLp X Y :=
    agentMean_mem_of_mem hm hdom.convex_prodSetLp hvz
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hdom.nonneg)
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  refine (Finset.sum_le_sum (g := fun _ ↦ D ^ 2) fun i _ ↦ ?_).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul])
  rw [PiLp.sub_apply, replicateLp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdom.prod_diam_le (hvz i) hmean) 2

end VariationalAndProjectionLemmas

section QuadraticWitnessesAndErrata

/-- Separable quadratic minimax kernel `quadSaddle x y = (1 / 2) * x ^ 2 - (1 / 2) * y ^ 2`. -/
noncomputable def quadSaddle (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * y ^ 2

@[simp]
theorem quadSaddle_apply (x y : ℝ) :
    quadSaddle x y = (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * y ^ 2 := by rfl

theorem hasLipschitzGrad_quadSaddle :
    TauCeti.HasLipschitzGrad 1
      (fun z : ZPoint ℝ ℝ ↦ quadSaddle (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z : ZPoint ℝ ℝ ↦ WithLp.toLp 2 ((WithLp.ofLp z).1, -(WithLp.ofLp z).2)) := by
  refine ⟨zero_le_one, fun z ↦ ?_, fun z z' ↦ ?_⟩
  · have hfun :
        (fun w : ZPoint ℝ ℝ ↦ quadSaddle (WithLp.ofLp w).1 (WithLp.ofLp w).2) =
        fun w : ZPoint ℝ ℝ ↦
          (1 / 2 : ℝ) * ‖(WithLp.fstL 2 ℝ ℝ ℝ) w‖ ^ 2 -
            (1 / 2 : ℝ) * ‖(WithLp.sndL 2 ℝ ℝ ℝ) w‖ ^ 2 := by
      funext w; simp [quadSaddle_apply, Real.norm_eq_abs, sq_abs]
    rw [hfun]
    have h₁ : HasFDerivAt (fun w : ZPoint ℝ ℝ ↦ (1 / 2 : ℝ) * ‖WithLp.fstL 2 ℝ ℝ ℝ w‖ ^ 2)
        ((1 / 2 : ℝ) • ((2 • innerSL ℝ (WithLp.ofLp z).1).comp (WithLp.fstL 2 ℝ ℝ ℝ))) z :=
      ((hasStrictFDerivAt_norm_sq (WithLp.ofLp z).1).hasFDerivAt.comp z
        (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt).const_smul (1 / 2 : ℝ)
    have h₂ : HasFDerivAt (fun w : ZPoint ℝ ℝ ↦ (1 / 2 : ℝ) * ‖WithLp.sndL 2 ℝ ℝ ℝ w‖ ^ 2)
        ((1 / 2 : ℝ) • ((2 • innerSL ℝ (WithLp.ofLp z).2).comp (WithLp.sndL 2 ℝ ℝ ℝ))) z :=
      ((hasStrictFDerivAt_norm_sq (WithLp.ofLp z).2).hasFDerivAt.comp z
        (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt).const_smul (1 / 2 : ℝ)
    refine (h₁.sub h₂).congr_fderiv ?_
    ext w; simp [WithLp.prod_inner_apply]; ring
  · have hsq : ‖WithLp.toLp 2 ((WithLp.ofLp z).1, -(WithLp.ofLp z).2) -
        WithLp.toLp 2 ((WithLp.ofLp z').1, -(WithLp.ofLp z').2)‖ ^ 2 = ‖z - z'‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp; ring
    rw [one_mul]
    exact le_of_sq_le_sq hsq.le (norm_nonneg _)

theorem isSaddlePointOn_quadSaddle :
    IsSaddlePointOn Set.univ Set.univ quadSaddle 0 0 := by
  intro x _ y _
  simp only [quadSaddle_apply]
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- Counterexample to the literal unsquared strong-monotonicity inequality in Lemma A.4 (`lem:mm`,
`appendix.tex:72`): on `quadSaddle` with `m = 1`, `n = 1`, `μ = 1`, `L = 1`, both
`IsComponentSmooth 1` and `IsGlobalStronglyConvexConcave 1` hold, while
`1 * ‖z - z'‖ ≤ ⟪g(z) - g(z'), z - z'⟫` fails at `z = (1 / 2, 0)` and `z' = (0, 0)`. -/
theorem erratum_lem_mm_unsquared_counterexample :
    let f : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ x y ↦ quadSaddle x y
    let gx : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ x _ ↦ x
    let gy : Fin 1 → Fin 1 → ℝ → ℝ → ℝ := fun _ _ _ y ↦ -y
    let z : ZPoint ℝ ℝ := WithLp.toLp 2 ((1 / 2 : ℝ), (0 : ℝ))
    let z' : ZPoint ℝ ℝ := WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))
    IsComponentSmooth 1 f gx gy ∧ IsGlobalStronglyConvexConcave 1 f ∧
      ¬ ((1 : ℝ) * ‖z - z'‖ ≤
        ⟪globalSaddleGrad gx gy z - globalSaddleGrad gx gy z', z - z'⟫_ℝ) := by
  intro f gx gy z z'
  have hsmooth : IsComponentSmooth 1 f gx gy := ⟨zero_lt_one, fun _ _ ↦ hasLipschitzGrad_quadSaddle⟩
  have hglob : globalObjective f = quadSaddle := by
    ext x y; simp [globalObjective_apply, localObjective_apply, f]
  have hsc : IsGlobalStronglyConvexConcave 1 f := by
    rw [isGlobalStronglyConvexConcave_iff_perturb zero_lt_one]
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · have hf0 : (fun x : ℝ ↦
          globalObjective f x y - (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        funext x; simp only [hglob, quadSaddle_apply, Real.norm_eq_abs, sq_abs]; ring
      rw [hf0]; exact convexOn_const 0 convex_univ
    · have hf0 : (fun y : ℝ ↦
          globalObjective f x y - (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        funext y; simp only [hglob, quadSaddle_apply, Real.norm_eq_abs, sq_abs]; ring
      rw [hf0]; exact concaveOn_const 0 convex_univ
  refine ⟨hsmooth, hsc, fun hle ↦ ?_⟩
  have hnorm : ‖z - z'‖ = 1 / 2 := by
    have hsq : ‖z - z'‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [z, z']
    exact le_antisymm (le_of_sq_le_sq hsq.le (by norm_num))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hinner : ⟪globalSaddleGrad gx gy z - globalSaddleGrad gx gy z', z - z'⟫_ℝ = 1 / 4 := by
    simp only [z, z', globalSaddleGrad_apply, Optimization.saddleGradOp_def,
      globalPartialGradX_apply, globalPartialGradY_apply, localPartialGradX_apply,
      localPartialGradY_apply, gx, gy, WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
      Prod.snd_sub, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  rw [hnorm, hinner] at hle
  norm_num at hle

/-- Joint multi-agent (`m = 2, n = 2`) non-vacuity witness for the unconstrained strongly
convex-strongly concave setting (`IsComponentSmooth`, `IsGlobalStronglyConvexConcave`,
`IsGraphGossipMatrix`, `IsGossipMixing`, and `IsSaddlePointOn Set.univ Set.univ`). -/
theorem witness_scsc_unconstrained :
    let f : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ x y ↦ quadSaddle x y
    let gx : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ x _ ↦ x
    let gy : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ _ y ↦ -y
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    IsComponentSmooth 1 f gx gy ∧
      IsGlobalStronglyConvexConcave 1 f ∧
      IsGraphGossipMatrix (⊤ : SimpleGraph (Fin 2)) W ∧
      Matrix.IsGossipMixing W ∧
      IsSaddlePointOn Set.univ Set.univ (globalObjective f) 0 0 := by
  intro f gx gy W
  have hsmooth : IsComponentSmooth 1 f gx gy := ⟨zero_lt_one, fun _ _ ↦ hasLipschitzGrad_quadSaddle⟩
  have hglob : globalObjective f = quadSaddle := by
    ext x y
    simp only [globalObjective_apply, localObjective_apply, f, Fin.sum_univ_two]
    ring
  have hsc : IsGlobalStronglyConvexConcave 1 f := by
    rw [isGlobalStronglyConvexConcave_iff_perturb zero_lt_one]
    refine ⟨fun y ↦ ?_, fun x ↦ ?_⟩
    · have hf0 : (fun x : ℝ ↦
          globalObjective f x y - (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        funext x; simp only [hglob, quadSaddle_apply, Real.norm_eq_abs, sq_abs]; ring
      rw [hf0]; exact convexOn_const 0 convex_univ
    · have hf0 : (fun y : ℝ ↦
          globalObjective f x y - (1 / 2 : ℝ) * ‖x‖ ^ 2 + (1 / 2 : ℝ) * ‖y‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        funext y; simp only [hglob, quadSaddle_apply, Real.norm_eq_abs, sq_abs]; ring
      rw [hf0]; exact concaveOn_const 0 convex_univ
  have herr := erratum_lem_fm_counterexample
  refine ⟨hsmooth, hsc, herr.1, herr.2.1, ?_⟩
  rw [hglob]; exact isSaddlePointOn_quadSaddle

/-- Joint multi-agent (`m = 2, n = 2`) non-vacuity witness for the constrained strongly
convex-strongly concave setting on `[-1, 1] × [-1, 1]` with diameter `D = √8`. -/
theorem witness_scsc_constrained :
    let f : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ x y ↦ quadSaddle x y
    let gx : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ x _ ↦ x
    let gy : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ _ y ↦ -y
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    let X : Set ℝ := Set.Icc (-1) 1
    let Y : Set ℝ := Set.Icc (-1) 1
    IsComponentSmooth 1 f gx gy ∧
      IsGlobalStronglyConvexConcave 1 f ∧
      IsCompactConvexDomain (Real.sqrt 8) X Y ∧
      IsGraphGossipMatrix (⊤ : SimpleGraph (Fin 2)) W ∧
      Matrix.IsGossipMixing W ∧
      (0 : ℝ) ∈ X ∧ (0 : ℝ) ∈ Y ∧
      IsSaddlePointOn X Y (globalObjective f) 0 0 := by
  intro f gx gy W X Y
  have hw := witness_scsc_unconstrained
  have hdom : IsCompactConvexDomain (Real.sqrt 8) X Y := by
    refine ⟨⟨0, by norm_num [X]⟩, ⟨0, by norm_num [Y]⟩, isCompact_Icc, isCompact_Icc,
      convex_Icc (-1) 1, convex_Icc (-1) 1, Real.sqrt_nonneg 8,
      fun x hx x' hx' y hy y' hy' ↦ ?_⟩
    rw [Real.sq_sqrt (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    nlinarith [hx.1, hx.2, hx'.1, hx'.2, hy.1, hy.2, hy'.1, hy'.2]
  refine ⟨hw.1, hw.2.1, hdom, hw.2.2.1, hw.2.2.2.1, by norm_num [X], by norm_num [Y], ?_⟩
  intro x _ y _
  exact hw.2.2.2.2 x (Set.mem_univ x) y (Set.mem_univ y)

/-- Joint multi-agent (`m = 2, n = 2`) non-vacuity witness for the constrained convex-concave
setting on `[-1, 1] × [-1, 1]`. -/
theorem witness_cc_constrained :
    let f : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ x y ↦ quadSaddle x y
    let gx : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ x _ ↦ x
    let gy : Fin 2 → Fin 2 → ℝ → ℝ → ℝ := fun _ _ _ y ↦ -y
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 4 / 5 else 1 / 5
    let X : Set ℝ := Set.Icc (-1) 1
    let Y : Set ℝ := Set.Icc (-1) 1
    IsComponentSmooth 1 f gx gy ∧
      IsGlobalConvexConcave f ∧
      IsCompactConvexDomain (Real.sqrt 8) X Y ∧
      IsGraphGossipMatrix (⊤ : SimpleGraph (Fin 2)) W ∧
      Matrix.IsGossipMixing W ∧
      IsSaddlePointOn X Y (globalObjective f) 0 0 := by
  intro f gx gy W X Y
  have hw := witness_scsc_constrained
  exact ⟨hw.1, hw.2.1.isGlobalConvexConcave, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1,
    hw.2.2.2.2.2.2.2⟩

end QuadraticWitnessesAndErrata

end ProjectionsAndLemmas

end Papers.arxiv_2202_00509
