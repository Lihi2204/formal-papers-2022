module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Jacek Gondzio, "Proximal
   stabilized Interior Point Methods for quadratic programming and low-frequency-updates
   preconditioning techniques", arXiv:2205.01775v1, https://arxiv.org/abs/2205.01775. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01775.InexactPPM

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Natural Residuals, Error Bounds, and Practical Stopping Criteria (Algorithm 1)

Formalization of Section 2.3 (*Inexact PPM: practical stopping criteria*) and Algorithm 1
(`\label{alg:Inexact_PPM}`) of Cipolla and Gondzio (`arXiv:2205.01775v1`) under standard Lean
axioms.

## Main declarations

- **Projection onto $D$ and normal-cone characterization**: `projPrimalDualDomain`,
  `projPrimalDualDomain_mem`, `projPrimalDualDomain_eq_hilbertProjection`,
  `norm_projPrimalDualDomain_sub_le`, `lipschitzWith_projPrimalDualDomain`,
  `continuous_projPrimalDualDomain`, `mem_convexNormalCone_primalDualDomain_iff_proj`.
- **Regularized and unregularized natural residuals**: `regNaturalResidual`,
  `regNaturalResidual_eq_zero_iff`, `naturalResidual`, `naturalResidual_eq_zero_iff`,
  `continuous_saddleAffineMap`, `continuous_naturalResidual`.
- **Subdifferential residual bounds and Algorithm 1 convergence**:
  `infDist_subproblemOperator_proj_le`, `norm_sub_saddleProxOp_le_regNaturalResidual`,
  `algorithm1_stopping_implies_criterionB`, `tendsto_naturalResidual_zero`,
  `algorithm1_outer_loop_terminates`.
- **Local linear error bound, sharpness counterexamples, and non-vacuity witness**:
  `exists_errorBound_naturalResidual`, `not_exists_global_errorBound_naturalResidual`,
  `exists_counterexample_unprojected_subdiff_residual`,
  `exists_nondegenerate_algorithm1_witness`.

## Source correspondence

- `Reg_Aug_IPM.tex`, Section 2.3 (`\eqref{eq:PPM_res_reg}`, `\eqref{eq:PPM_res}`, lines 377–415):
  `projPrimalDualDomain`, `mem_convexNormalCone_primalDualDomain_iff_proj`, `regNaturalResidual`,
  `naturalResidual`, `infDist_subproblemOperator_proj_le`,
  `norm_sub_saddleProxOp_le_regNaturalResidual`, `exists_errorBound_naturalResidual`,
  `not_exists_global_errorBound_naturalResidual`,
  `exists_counterexample_unprojected_subdiff_residual`.
- `Reg_Aug_IPM.tex`, Algorithm 1 (`\label{alg:Inexact_PPM}`, lines 418–426):
  `algorithm1_stopping_implies_criterionB`, `tendsto_naturalResidual_zero`,
  `algorithm1_outer_loop_terminates`, `exists_nondegenerate_algorithm1_witness`.

## Formalization notes

- **Projection in the subdifferential residual bound** (`Reg_Aug_IPM.tex`, line 398): the bound
  $\mathrm{dist}(0, S_k(p)) \le \tau_1 \|r_k(z)\|$ holds at the projected point
  $p = z - r_k(z) = \Pi_D(z - \Phi_{H,g,A,b}(z) - \Sigma(z - z_k))$
  (`infDist_subproblemOperator_proj_le`), whereas at unprojected interior points $z \in D$ the
  ratio $\mathrm{dist}(0, S_k(z)) / \|r_k(z)\|$ can be arbitrarily large
  (`exists_counterexample_unprojected_subdiff_residual`). Nevertheless, the iterate-to-resolvent
  bound $\|z - \mathcal{P}(z_k)\| \le (\tau_1 / \min\{\rho, \delta\}) \|r_k(z)\|$ holds directly at
  $z$ (`norm_sub_saddleProxOp_le_regNaturalResidual`), so Algorithm 1 still implies Criterion `(B)`
  (`algorithm1_stopping_implies_criterionB`).
- **Bounded-sublevel domain of the natural residual error bound** (`Reg_Aug_IPM.tex`, line 414):
  the text writes $\mathrm{dist}(0, T_{\mathcal{L}}^{-1}(\mathbf{x}, \mathbf{y})) =
  O(\|r(\mathbf{x}, \mathbf{y})\|)$ (with transposed arguments for
  $\mathrm{dist}((\mathbf{x}, \mathbf{y}), T_{\mathcal{L}}^{-1}(0))$) without a boundedness
  restriction. On every bounded-distance sublevel
  $\{z \mid \mathrm{dist}(z, T_{\mathcal{L}}^{-1}(0)) \le R\}$ the linear error bound holds
  (`exists_errorBound_naturalResidual`), whereas globally on $D = \mathbb{R}_{\ge 0} \times
  \mathbb{R}$ no uniform constant exists even when $H = 0$, $g = 1$
  (`not_exists_global_errorBound_naturalResidual`).
-/

public section

namespace Papers.arxiv_2205_01775

open Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

section NaturalResiduals

/-- Euclidean orthogonal projection onto `primalDualDomain dFree dPos m`, clamping the
nonnegative primal block via $\max(0, \cdot)$. -/
def projPrimalDualDomain (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) : PrimalDualSpace dFree dPos m :=
  WithLp.toLp 2
    (WithLp.toLp 2 (Sum.elim (fun i ↦ z.ofLp.1 (Sum.inl i))
      (fun i ↦ max 0 (z.ofLp.1 (Sum.inr i)))),
     z.ofLp.2)

/-- Definitional unfolding of `projPrimalDualDomain`. -/
theorem projPrimalDualDomain_def (dFree dPos m : ℕ) :
    projPrimalDualDomain dFree dPos m = fun z ↦
      WithLp.toLp 2
        (WithLp.toLp 2 (Sum.elim (fun i ↦ z.ofLp.1 (Sum.inl i))
          (fun i ↦ max 0 (z.ofLp.1 (Sum.inr i)))),
         z.ofLp.2) := by
  rfl

/-- Unconstrained primal coordinate evaluation of `projPrimalDualDomain`. -/
@[grind =]
theorem projPrimalDualDomain_apply_inl (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) (i : Fin dFree) :
    (projPrimalDualDomain dFree dPos m z).ofLp.1 (Sum.inl i) = z.ofLp.1 (Sum.inl i) := by
  rfl

/-- Nonnegative primal coordinate evaluation of `projPrimalDualDomain`. -/
@[grind =]
theorem projPrimalDualDomain_apply_inr (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) (i : Fin dPos) :
    (projPrimalDualDomain dFree dPos m z).ofLp.1 (Sum.inr i) = max 0 (z.ofLp.1 (Sum.inr i)) := by
  rfl

/-- Dual coordinate evaluation of `projPrimalDualDomain`. -/
@[grind =]
theorem projPrimalDualDomain_apply_snd (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) (j : Fin m) :
    (projPrimalDualDomain dFree dPos m z).ofLp.2 j = z.ofLp.2 j := by
  rfl

@[simp]
private lemma projPrimalDualDomain_fst_inl (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) (i : Fin dFree) :
    (WithLp.fst (projPrimalDualDomain dFree dPos m z)).ofLp (Sum.inl i) =
      (WithLp.fst z).ofLp (Sum.inl i) := by
  rfl

@[simp]
private lemma projPrimalDualDomain_fst_inr (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) (i : Fin dPos) :
    (WithLp.fst (projPrimalDualDomain dFree dPos m z)).ofLp (Sum.inr i) =
      max 0 ((WithLp.fst z).ofLp (Sum.inr i)) := by
  rfl

@[simp]
private lemma projPrimalDualDomain_snd_eq (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) :
    WithLp.snd (projPrimalDualDomain dFree dPos m z) = WithLp.snd z := by
  rfl

/-- `projPrimalDualDomain dFree dPos m z` always lies in `primalDualDomain dFree dPos m`. -/
theorem projPrimalDualDomain_mem (dFree dPos m : ℕ) (z : PrimalDualSpace dFree dPos m) :
    projPrimalDualDomain dFree dPos m z ∈ primalDualDomain dFree dPos m := by
  rw [mem_primalDualDomain_iff]
  intro i
  rw [projPrimalDualDomain_apply_inr]
  exact le_max_left 0 _

/-- Nonexpansiveness of `projPrimalDualDomain dFree dPos m` in the Euclidean product norm. -/
theorem norm_projPrimalDualDomain_sub_le (dFree dPos m : ℕ)
    (z₁ z₂ : PrimalDualSpace dFree dPos m) :
    ‖projPrimalDualDomain dFree dPos m z₁ - projPrimalDualDomain dFree dPos m z₂‖ ≤ ‖z₁ - z₂‖ := by
  have hmax_sq : ∀ a b : ℝ, (max 0 a - max 0 b) ^ 2 ≤ (a - b) ^ 2 := fun a b ↦ by
    have habs : |max 0 a - max 0 b| ≤ |a - b| := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
          abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]
        linarith
      · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
          abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]
        linarith
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
        exact abs_nonneg _
    exact sq_le_sq.mpr habs
  have hsq : ‖projPrimalDualDomain dFree dPos m z₁ - projPrimalDualDomain dFree dPos m z₂‖ ^ 2 ≤
      ‖z₁ - z₂‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    refine add_le_add ?_ (by simp)
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine add_le_add (by simp) (Finset.sum_le_sum fun i _ ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    exact hmax_sq _ _
  nlinarith [norm_nonneg (projPrimalDualDomain dFree dPos m z₁ -
    projPrimalDualDomain dFree dPos m z₂), norm_nonneg (z₁ - z₂)]

/-- `projPrimalDualDomain dFree dPos m` is $1$-Lipschitz. -/
theorem lipschitzWith_projPrimalDualDomain (dFree dPos m : ℕ) :
    LipschitzWith 1 (projPrimalDualDomain dFree dPos m) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    simpa [dist_eq_norm] using norm_projPrimalDualDomain_sub_le dFree dPos m z₁ z₂

/-- Continuity of `projPrimalDualDomain dFree dPos m`. -/
theorem continuous_projPrimalDualDomain (dFree dPos m : ℕ) :
    Continuous (projPrimalDualDomain dFree dPos m) :=
  (lipschitzWith_projPrimalDualDomain dFree dPos m).continuous

/-- `projPrimalDualDomain dFree dPos m z` agrees with `GameTheory.hilbertProjection` onto
`primalDualDomain dFree dPos m`. -/
theorem projPrimalDualDomain_eq_hilbertProjection (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) :
    projPrimalDualDomain dFree dPos m z =
      GameTheory.hilbertProjection (primalDualDomain dFree dPos m)
        (nonempty_primalDualDomain dFree dPos m)
        (isClosed_primalDualDomain dFree dPos m).isComplete
        (convex_primalDualDomain dFree dPos m) z := by
  refine (GameTheory.eq_hilbertProjection_iff (nonempty_primalDualDomain dFree dPos m)
    (isClosed_primalDualDomain dFree dPos m).isComplete
    (convex_primalDualDomain dFree dPos m)).mpr ⟨projPrimalDualDomain_mem dFree dPos m z, ?_⟩
  have hnc : z - projPrimalDualDomain dFree dPos m z ∈
      VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m)
        (projPrimalDualDomain dFree dPos m z) := by
    rw [mem_convexNormalCone_primalDualDomain_iff]
    refine ⟨fun _ ↦ le_max_left 0 _, fun i ↦ by simp, fun i ↦ ?_, fun j ↦ by simp⟩
    simp only [WithLp.ofLp_sub, Prod.fst_sub, PiLp.sub_apply, projPrimalDualDomain_apply_inr]
    refine ⟨fun hpos ↦ ?_, fun hzero ↦ ?_⟩
    · have h0 : 0 < z.ofLp.1 (Sum.inr i) := by simpa using hpos
      rw [max_eq_right h0.le, sub_self]
    · have hle : z.ofLp.1 (Sum.inr i) ≤ 0 := max_eq_left_iff.mp hzero
      rw [max_eq_left hle, sub_zero]; exact hle
  exact (VariationalAnalysis.mem_convexNormalCone_iff.mp hnc).2

/-- Projection characterization of the convex normal cone $N_D(z)$:
$v \in N_D(z) \iff \Pi_D(z + v) = z$. -/
theorem mem_convexNormalCone_primalDualDomain_iff_proj {dFree dPos m : ℕ}
    (z v : PrimalDualSpace dFree dPos m) :
    v ∈ VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m) z ↔
      projPrimalDualDomain dFree dPos m (z + v) = z := by
  rw [projPrimalDualDomain_eq_hilbertProjection, eq_comm,
    GameTheory.eq_hilbertProjection_iff (nonempty_primalDualDomain dFree dPos m)
      (isClosed_primalDualDomain dFree dPos m).isComplete
      (convex_primalDualDomain dFree dPos m),
    VariationalAnalysis.mem_convexNormalCone_iff, add_sub_cancel_left]

/-- Regularized natural residual of the proximal subproblem:
$r_k(z) = z - \Pi_D\bigl(z - (\Phi(z) + \Sigma(z - z_k))\bigr)$. -/
noncomputable def regNaturalResidual {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (ρ δ : ℝ) (zk z : PrimalDualSpace dFree dPos m) :
    PrimalDualSpace dFree dPos m :=
  z - projPrimalDualDomain dFree dPos m
    (z - (saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk)))

/-- Definitional unfolding of `regNaturalResidual`. -/
theorem regNaturalResidual_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (zk : PrimalDualSpace dFree dPos m) :
    regNaturalResidual H g A b ρ δ zk = fun z ↦
      z - projPrimalDualDomain dFree dPos m
        (z - (saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk))) := by
  rfl

/-- Evaluation formula for `regNaturalResidual`. -/
@[simp, grind =]
theorem regNaturalResidual_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (ρ δ : ℝ) (zk z : PrimalDualSpace dFree dPos m) :
    regNaturalResidual H g A b ρ δ zk z =
      z - projPrimalDualDomain dFree dPos m
        (z - (saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk))) := by
  rfl

/-- Vanishing of `regNaturalResidual`: $r_k(z) = 0 \iff z = \mathcal{P}(z_k)$. -/
theorem regNaturalResidual_eq_zero_iff {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (zk z : PrimalDualSpace dFree dPos m) :
    regNaturalResidual H g A b ρ δ zk z = 0 ↔
      z = saddleProxOp H g A b ρ δ zk := by
  rw [regNaturalResidual_apply, sub_eq_zero, eq_comm,
    show z - (saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk)) =
      z + -(saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk)) by abel,
    ← mem_convexNormalCone_primalDualDomain_iff_proj,
    ← zero_mem_subproblemOperator_iff_eq_saddleProxOp hH g A b hρ hδ zk z,
    mem_subproblemOperator_iff, mem_saddleOperator_iff]
  simp [sub_eq_add_neg, add_assoc]

/-- Natural residual of the KKT saddle problem: $r(z) = z - \Pi_D(z - \Phi(z))$. -/
noncomputable def naturalResidual {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (z : PrimalDualSpace dFree dPos m) :
    PrimalDualSpace dFree dPos m :=
  z - projPrimalDualDomain dFree dPos m (z - saddleAffineMap H g A b z)

/-- Definitional unfolding of `naturalResidual`. -/
theorem naturalResidual_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    naturalResidual H g A b = fun z ↦
      z - projPrimalDualDomain dFree dPos m (z - saddleAffineMap H g A b z) := by
  rfl

/-- Evaluation formula for `naturalResidual`. -/
@[simp, grind =]
theorem naturalResidual_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (z : PrimalDualSpace dFree dPos m) :
    naturalResidual H g A b z =
      z - projPrimalDualDomain dFree dPos m (z - saddleAffineMap H g A b z) := by
  rfl

/-- Vanishing of `naturalResidual`: $r(z) = 0 \iff z \in T_{\mathcal{L}}^{-1}(0)$. -/
theorem naturalResidual_eq_zero_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (z : PrimalDualSpace dFree dPos m) :
    naturalResidual H g A b z = 0 ↔
      z ∈ MonotoneOperator.zeroSet (saddleOperator H g A b) := by
  rw [naturalResidual_apply, sub_eq_zero, eq_comm,
    show z - saddleAffineMap H g A b z = z + -saddleAffineMap H g A b z by abel,
    ← mem_convexNormalCone_primalDualDomain_iff_proj, MonotoneOperator.mem_zeroSet_iff,
    mem_saddleOperator_iff, zero_sub]

/-- Continuity of `saddleAffineMap H g A b`. -/
theorem continuous_saddleAffineMap {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    Continuous (saddleAffineMap H g A b) := by
  have hdecomp : saddleAffineMap H g A b =
      fun z ↦ saddleLinearMap H A z + saddleAffineMap H g A b 0 := by
    funext z
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply PiLp.ext; rintro (i | i) <;> (simp [saddleAffineMap_apply, sub_eq_add_neg]; abel)
    · apply PiLp.ext; intro j; simp [saddleAffineMap_apply, sub_eq_add_neg]
  rw [hdecomp]
  exact (saddleLinearMap H A).continuous.add continuous_const

/-- Continuity of `naturalResidual H g A b`. -/
theorem continuous_naturalResidual {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    Continuous (naturalResidual H g A b) := by
  rw [naturalResidual_def]
  exact continuous_id.sub <|
    (continuous_projPrimalDualDomain dFree dPos m).comp <|
      continuous_id.sub (continuous_saddleAffineMap H g A b)

private lemma norm_sub_clm_apply_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (r : E) : ‖r - L r‖ ≤ (1 + ‖L‖) * ‖r‖ := by
  have h1 : ‖r - L r‖ ≤ ‖r‖ + ‖L r‖ := norm_sub_le r (L r)
  have h2 : ‖L r‖ ≤ ‖L‖ * ‖r‖ := L.le_opNorm r
  linarith

private lemma exists_mem_subproblemOperator_proj_of_regNaturalResidual {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (ρ δ : ℝ) (zk z : PrimalDualSpace dFree dPos m) :
    let r := regNaturalResidual H g A b ρ δ zk z
    let p := z - r
    ∃ w ∈ subproblemOperator H g A b ρ δ zk p,
      ‖w‖ ≤ (1 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖) * ‖r‖ := by
  intro r p
  set q := z - (saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk))
  have hp_eq : p = projPrimalDualDomain dFree dPos m q := by
    dsimp only [p, r]
    rw [regNaturalResidual_apply]
    abel
  have hnc : q - p ∈ VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m) p := by
    rw [mem_convexNormalCone_primalDualDomain_iff_proj, add_sub_cancel, ← hp_eq]
  let L := saddleLinearMap H A + regMetricOp dFree dPos m ρ δ
  refine ⟨r - L r, ?_, norm_sub_clm_apply_le L r⟩
  rw [mem_subproblemOperator_iff, mem_saddleOperator_iff]
  have hr_zp : r = z - p := (sub_sub_self z r).symm
  have hlin : saddleAffineMap H g A b z - saddleAffineMap H g A b p =
      saddleLinearMap H A r := by
    rw [hr_zp]
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply PiLp.ext; rintro (i | i) <;> (simp [saddleAffineMap_apply, sub_eq_add_neg]; abel)
    · apply PiLp.ext; intro j; simp [saddleAffineMap_apply, sub_eq_add_neg]
  have hreg : regMetricOp dFree dPos m ρ δ (z - zk) - regMetricOp dFree dPos m ρ δ (p - zk) =
      regMetricOp dFree dPos m ρ δ r := by
    rw [← map_sub, show (z - zk) - (p - zk) = r by dsimp only [p]; abel]
  have hLr : L r = saddleLinearMap H A r + regMetricOp dFree dPos m ρ δ r := add_apply _ _ r
  have hid : (r - L r) - regMetricOp dFree dPos m ρ δ (p - zk) - saddleAffineMap H g A b p =
      q - p := by
    rw [hLr, ← hlin, ← hreg, hr_zp]
    dsimp only [q]
    abel
  exact hid ▸ hnc

/-- Subproblem residual bound at the projected point $p = z - r_k(z)$:
$p \in D$ and
$\mathrm{dist}(0, S_k(p)) \le (2 + \|L + \Sigma\|)\,\|r_k(z)\|$. -/
theorem infDist_subproblemOperator_proj_le {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (ρ δ : ℝ) (zk z : PrimalDualSpace dFree dPos m) :
    let r := regNaturalResidual H g A b ρ δ zk z
    let p := z - r
    p ∈ primalDualDomain dFree dPos m ∧
      Metric.infDist 0 (subproblemOperator H g A b ρ δ zk p) ≤
        (2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖) * ‖r‖ := by
  intro r p
  have hp_mem : p ∈ primalDualDomain dFree dPos m := by
    rw [show p = projPrimalDualDomain dFree dPos m
      (z - (saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk))) by
      dsimp only [p, r]; rw [regNaturalResidual_apply]; abel]
    exact projPrimalDualDomain_mem dFree dPos m _
  obtain ⟨w, hw_mem, hw_le⟩ :=
    exists_mem_subproblemOperator_proj_of_regNaturalResidual H g A b ρ δ zk z
  refine ⟨hp_mem, ((Metric.infDist_le_dist_of_mem hw_mem).trans_eq (dist_zero_left w)).trans ?_⟩
  linarith [norm_nonneg r]

/-- Pointwise proximal error bound in terms of the regularized natural residual:
$\|z - \mathcal{P}(z_k)\| \le \frac{\min\{\rho, \delta\} + 2 + \|L + \Sigma\|}{\min\{\rho, \delta\}}
\|r_k(z)\|$. -/
theorem norm_sub_saddleProxOp_le_regNaturalResidual {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (zk z : PrimalDualSpace dFree dPos m) :
    ‖z - saddleProxOp H g A b ρ δ zk‖ ≤
      ((min ρ δ + 2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖) / min ρ δ) *
        ‖regNaturalResidual H g A b ρ δ zk z‖ := by
  set r := regNaturalResidual H g A b ρ δ zk z
  set p := z - r
  set Pzk := saddleProxOp H g A b ρ δ zk
  obtain ⟨w, hw_mem, hw_le⟩ :=
    exists_mem_subproblemOperator_proj_of_regNaturalResidual H g A b ρ δ zk z
  have hmin_pos : 0 < min ρ δ := lt_min hρ hδ
  have hp_le := (norm_sub_saddleProxOp_le_of_mem_subproblemOperator hH g A b hρ hδ hw_mem).trans
    (mul_le_mul_of_nonneg_left hw_le (one_div_nonneg.mpr hmin_pos.le))
  have htri : ‖z - Pzk‖ ≤ ‖r‖ + ‖p - Pzk‖ := by
    have h1 := norm_add_le r (p - Pzk)
    have h2 : r + (p - Pzk) = z - Pzk := by dsimp only [p]; abel
    rwa [h2] at h1
  have hcoeff : ‖r‖ + (1 / min ρ δ) *
      ((1 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖) * ‖r‖) ≤
      ((min ρ δ + 2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖) / min ρ δ) * ‖r‖ := by
    have hdiff : ((min ρ δ + 2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖) / min ρ δ) *
        ‖r‖ - (‖r‖ + (1 / min ρ δ) *
        ((1 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖) * ‖r‖)) =
        (1 / min ρ δ) * ‖r‖ := by
      field_simp [hmin_pos.ne']; ring
    linarith [mul_nonneg (one_div_nonneg.mpr hmin_pos.le) (norm_nonneg r)]
  linarith

/-- Geometric regularized natural-residual stopping bound implies `InexactCriterionB`: if
$\|r_k(z_{k+1})\| \le \frac{\min\{\rho, \delta\}}{\min\{\rho, \delta\} + 2 + \|L + \Sigma\|}
\sigma_r^k \min\{1, \|z_{k+1} - z_k\|\}$ with $0 \le \sigma_r$, then `InexactCriterionB` holds with
$\varepsilon_k = \sigma_r^k$. -/
theorem algorithm1_stopping_implies_criterionB {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    {z : ℕ → PrimalDualSpace dFree dPos m} {σr : ℝ} (hσr : 0 ≤ σr)
    (hstop : ∀ k : ℕ,
      ‖regNaturalResidual H g A b ρ δ (z k) (z (k + 1))‖ ≤
        (min ρ δ / (min ρ δ + 2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖)) *
          σr ^ k * min 1 ‖z (k + 1) - z k‖) :
    InexactCriterionB H g A b ρ δ z (fun k ↦ σr ^ k) := by
  rw [inexactCriterionB_iff]
  refine ⟨fun k ↦ pow_nonneg hσr k, fun k ↦ ?_⟩
  have hmin_pos : 0 < min ρ δ := lt_min hρ hδ
  set K := min ρ δ + 2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖
  have hK_pos : 0 < K := by positivity
  calc ‖z (k + 1) - saddleProxOp H g A b ρ δ (z k)‖
      ≤ (K / min ρ δ) * ‖regNaturalResidual H g A b ρ δ (z k) (z (k + 1))‖ :=
          norm_sub_saddleProxOp_le_regNaturalResidual hH g A b hρ hδ (z k) (z (k + 1))
    _ ≤ (K / min ρ δ) * ((min ρ δ / K) * σr ^ k * min 1 ‖z (k + 1) - z k‖) :=
          mul_le_mul_of_nonneg_left (hstop k) (div_nonneg hK_pos.le hmin_pos.le)
    _ = σr ^ k * min 1 ‖z (k + 1) - z k‖ := by field_simp [hmin_pos.ne', hK_pos.ne']

/-- Along any `InexactCriterionA` sequence with $\sum_{k=0}^\infty \varepsilon_k < \infty$ and
$T_{\mathcal{L}}^{-1}(0) \neq \varnothing$, the unregularized natural residual norm
$\|r(z_k)\|$ converges to $0$. -/
theorem tendsto_naturalResidual_zero {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m} {ε : ℕ → ℝ}
    (hε_sum : Summable ε) (hA : InexactCriterionA H g A b ρ δ z ε) :
    Tendsto (fun k ↦ ‖naturalResidual H g A b (z k)‖) atTop (𝓝 0) := by
  obtain ⟨zStar, hzStar, hz_tend, _⟩ := theorem1_item2_convergence hH g A b hρ hδ hΛ hε_sum hA
  have hr_zero : naturalResidual H g A b zStar = 0 :=
    (naturalResidual_eq_zero_iff H g A b zStar).mpr hzStar
  have hr_tend : Tendsto (fun k ↦ naturalResidual H g A b (z k)) atTop (𝓝 0) := by
    rw [← hr_zero]
    exact ((continuous_naturalResidual H g A b).tendsto zStar).comp hz_tend
  exact tendsto_zero_iff_norm_tendsto_zero.mp hr_tend

/-- Finite outer-loop termination under geometric regularized natural-residual decay: for every
outer tolerance $tol > 0$ and decay factor $\sigma_r \in (0, 1)$, any sequence satisfying the
regularized natural-residual stopping rule satisfies `InexactCriterionB`, drives $\|r(z_k)\| \to 0$,
and reaches $\|r(z_K)\| \le tol$ at a finite outer iteration $K$. -/
theorem algorithm1_outer_loop_terminates {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ} (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos) (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) {ρ δ tol σr : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (htol : 0 < tol) (hσr : σr ∈ Set.Ioo (0 : ℝ) 1)
    (hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty)
    {z : ℕ → PrimalDualSpace dFree dPos m}
    (hstop : ∀ k : ℕ,
      ‖regNaturalResidual H g A b ρ δ (z k) (z (k + 1))‖ ≤
        (min ρ δ / (min ρ δ + 2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m ρ δ‖)) *
          σr ^ k * min 1 ‖z (k + 1) - z k‖) :
    InexactCriterionB H g A b ρ δ z (fun k ↦ σr ^ k) ∧
      Tendsto (fun k ↦ ‖naturalResidual H g A b (z k)‖) atTop (𝓝 0) ∧
      ∃ K : ℕ, ‖naturalResidual H g A b (z K)‖ ≤ tol := by
  have hB := algorithm1_stopping_implies_criterionB hH g A b hρ hδ hσr.1.le hstop
  have hsum : Summable (fun k : ℕ ↦ σr ^ k) := summable_geometric_of_lt_one hσr.1.le hσr.2
  have hres := tendsto_naturalResidual_zero hH g A b hρ hδ hΛ hsum
    (inexactCriterionB_imp_inexactCriterionA hB)
  obtain ⟨K, hK⟩ := (hres.eventually (gt_mem_nhds htol)).exists
  exact ⟨hB, hres, K, hK.le⟩

/-- Local linear error bound for the natural residual on every distance-bounded sublevel set:
for any $R \in \mathbb{R}$, there exists $c > 0$ such that
$\mathrm{dist}(z, T_{\mathcal{L}}^{-1}(0)) \le c \|r(z)\|$ whenever
$\mathrm{dist}(z, T_{\mathcal{L}}^{-1}(0)) \le R$. -/
theorem exists_errorBound_naturalResidual {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (R : ℝ) :
    ∃ c > 0, ∀ z : PrimalDualSpace dFree dPos m,
      Metric.infDist z (MonotoneOperator.zeroSet (saddleOperator H g A b)) ≤ R →
        Metric.infDist z (MonotoneOperator.zeroSet (saddleOperator H g A b)) ≤
          c * ‖naturalResidual H g A b z‖ := by
  obtain ⟨a, δ₀, hLip_def⟩ := theorem1_item4_polyhedral_zeroLipschitz H g A b
  obtain ⟨ha_pos, hδ₀_pos, hLip⟩ := (isZeroLipschitzAtZero_iff _ _ _).mp hLip_def
  let Λ := MonotoneOperator.zeroSet (saddleOperator H g A b)
  let K₁ : ℝ := 2 + ‖saddleLinearMap H A + regMetricOp dFree dPos m 1 1‖
  have hK₁_pos : 0 < K₁ := by positivity
  let c : ℝ := max (1 + a * K₁) (max R 0 * (K₁ + 1) / δ₀) + 1
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun z hzR ↦ ?_⟩
  set r := naturalResidual H g A b z
  have hr_eq : r = regNaturalResidual H g A b 1 1 z z := by
    rw [regNaturalResidual_apply, sub_self, map_zero, add_zero]
    exact naturalResidual_apply H g A b z
  rcases lt_or_ge ‖r‖ (δ₀ / (K₁ + 1)) with hr_lt | hr_ge
  · obtain ⟨w, hw_mem, hw_le⟩ :=
      exists_mem_subproblemOperator_proj_of_regNaturalResidual H g A b 1 1 z z
    rw [← hr_eq] at hw_mem hw_le
    set p := z - r
    set u := w - regMetricOp dFree dPos m 1 1 (p - z)
    have hu_mem : u ∈ saddleOperator H g A b p :=
      (mem_subproblemOperator_iff H g A b 1 1 z p w).mp hw_mem
    have hreg_norm : ‖regMetricOp dFree dPos m 1 1 (p - z)‖ ≤ ‖r‖ := by
      have hM1 := isMetricOperator_regMetricOp dFree dPos m zero_lt_one zero_lt_one
      have h1 := MonotoneOperator.norm_apply_le_sqrt_upper_mul_metricNorm hM1 (p - z)
      have h2 := MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM1 (p - z)
      rw [max_self, Real.sqrt_one, one_mul] at h1 h2
      simpa [p, norm_neg] using h1.trans h2
    have hu_le : ‖u‖ ≤ K₁ * ‖r‖ := by
      have htri : ‖u‖ ≤ ‖w‖ + ‖regMetricOp dFree dPos m 1 1 (p - z)‖ := norm_sub_le _ _
      dsimp only [K₁]
      linarith
    have hu_ball : u ∈ Metric.ball (0 : PrimalDualSpace dFree dPos m) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖u‖ ≤ K₁ * ‖r‖ := hu_le
        _ < K₁ * (δ₀ / (K₁ + 1)) := mul_lt_mul_of_pos_left hr_lt hK₁_pos
        _ ≤ (K₁ + 1) * (δ₀ / (K₁ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ₀_pos.le (by positivity))
        _ = δ₀ := mul_div_cancel₀ δ₀ (by positivity)
    have hp_inf : Metric.infDist p Λ ≤ a * K₁ * ‖r‖ :=
      (hLip u hu_ball p (MonotoneOperator.mem_opInv_iff.mpr hu_mem)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu_le ha_pos.le)
    have hz_inf : Metric.infDist z Λ ≤ (1 + a * K₁) * ‖r‖ := by
      have htri : Metric.infDist z Λ ≤ Metric.infDist p Λ + dist z p :=
        Metric.infDist_le_infDist_add_dist
      have hdist : dist z p = ‖r‖ := by rw [dist_eq_norm, sub_sub_self]
      linarith
    have hc_ge : 1 + a * K₁ ≤ c := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
    exact hz_inf.trans (mul_le_mul_of_nonneg_right hc_ge (norm_nonneg r))
  · have hR_le : R ≤ (max R 0 * (K₁ + 1) / δ₀) * ‖r‖ := by
      calc R ≤ max R 0 := le_max_left R 0
        _ = (max R 0 * (K₁ + 1) / δ₀) * (δ₀ / (K₁ + 1)) := by
            field_simp [hδ₀_pos.ne', (by positivity : K₁ + 1 ≠ 0)]
        _ ≤ (max R 0 * (K₁ + 1) / δ₀) * ‖r‖ :=
            mul_le_mul_of_nonneg_left hr_ge (by positivity)
    have hc_ge : max R 0 * (K₁ + 1) / δ₀ ≤ c :=
      le_trans (le_max_right _ _) (le_add_of_nonneg_right zero_le_one)
    exact hzR.trans (hR_le.trans (mul_le_mul_of_nonneg_right hc_ge (norm_nonneg r)))

private noncomputable def mkPD011 (x y : ℝ) : PrimalDualSpace 0 1 1 :=
  WithLp.toLp 2
    (WithLp.toLp 2 (Sum.elim Fin.elim0 (fun _ : Fin 1 ↦ x)),
     WithLp.toLp 2 (fun _ : Fin 1 ↦ y))

private lemma eq_mkPD011 (z : PrimalDualSpace 0 1 1) :
    z = mkPD011 (z.ofLp.1 (Sum.inr 0)) (z.ofLp.2 0) := by
  apply WithLp.ofLp_injective 2; apply Prod.ext
  · apply PiLp.ext; rintro (i | i)
    · exact i.elim0
    · fin_cases i; rfl
  · apply PiLp.ext; intro j; fin_cases j; rfl

private lemma norm_mkPD011_zero (x : ℝ) : ‖mkPD011 x 0‖ = |x| := by
  rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  simp [mkPD011, Real.sqrt_sq_eq_abs]

private lemma abs_fst_inr_le_norm_pd011 (z : PrimalDualSpace 0 1 1) :
    |(WithLp.fst z).ofLp (Sum.inr 0)| ≤ ‖z‖ := by
  have hsq : ((WithLp.fst z).ofLp (Sum.inr 0)) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Fintype.sum_sum_type, Fin.sum_univ_zero, Fin.sum_univ_one, Fin.sum_univ_one, zero_add]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg ((WithLp.snd z).ofLp 0)]
  simpa only [Real.sqrt_sq_eq_abs] using
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg z))

/-- Counterexample on $d_{\mathrm{free}} = 0, d_{\mathrm{pos}} = 1, m = 1$ ($1 \le m \le d$)
showing that no global error bound $\mathrm{dist}(z, T_{\mathcal{L}}^{-1}(0)) \le c \|r(z)\|$ holds
even on $D = \mathbb{R}_{\ge 0} \times \mathbb{R}$ without a bounded-sublevel restriction when
$H = 0$. -/
theorem not_exists_global_errorBound_naturalResidual :
    ∃ (H : Matrix (Fin 0 ⊕ Fin 1) (Fin 0 ⊕ Fin 1) ℝ)
      (g : PrimalSpace 0 1)
      (A : Matrix (Fin 1) (Fin 0 ⊕ Fin 1) ℝ)
      (b : DualSpace 1),
      H.PosSemidef ∧
      (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty ∧
      ¬ ∃ c > 0, ∀ z ∈ primalDualDomain 0 1 1,
        Metric.infDist z (MonotoneOperator.zeroSet (saddleOperator H g A b)) ≤
          c * ‖naturalResidual H g A b z‖ := by
  let H : Matrix (Fin 0 ⊕ Fin 1) (Fin 0 ⊕ Fin 1) ℝ := 0
  let g : PrimalSpace 0 1 := WithLp.toLp 2 (Sum.elim Fin.elim0 (fun _ : Fin 1 ↦ (1 : ℝ)))
  let A : Matrix (Fin 1) (Fin 0 ⊕ Fin 1) ℝ := 0
  let b : DualSpace 1 := 0
  have hsaddle : ∀ u : PrimalDualSpace 0 1 1, saddleAffineMap H g A b u = mkPD011 1 0 := fun u ↦ by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply PiLp.ext; rintro (i | i)
      · exact i.elim0
      · fin_cases i; simp [saddleAffineMap_apply, H, g, A, mkPD011]
    · apply PiLp.ext; intro j; fin_cases j; simp [saddleAffineMap_apply, A, b, mkPD011]
  have hzero_mem : (0 : PrimalDualSpace 0 1 1) ∈
      MonotoneOperator.zeroSet (saddleOperator H g A b) := by
    rw [mem_zeroSet_saddleOperator_iff_vi, hsaddle, mem_convexNormalCone_primalDualDomain_iff]
    refine ⟨fun _ ↦ le_rfl, fun i ↦ i.elim0,
      fun i ↦ ⟨fun h ↦ absurd h (by norm_num),
        fun _ ↦ by rw [Subsingleton.elim i 0]; norm_num [mkPD011]⟩,
      fun j ↦ by fin_cases j; simp [mkPD011]⟩
  have hzero_primal : ∀ u ∈ MonotoneOperator.zeroSet (saddleOperator H g A b),
      (WithLp.fst u).ofLp (Sum.inr 0) = 0 := by
    intro u hu
    rw [mem_zeroSet_saddleOperator_iff_vi, hsaddle, mem_convexNormalCone_primalDualDomain_iff] at hu
    rcases hu with ⟨hnn, _, hinr, _⟩
    rcases lt_or_eq_of_le (hnn 0) with hp | hz
    · exfalso; have h1 := (hinr 0).1 hp; norm_num [mkPD011] at h1
    · exact hz.symm
  have hne : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty := ⟨0, hzero_mem⟩
  refine ⟨H, g, A, b, Matrix.PosSemidef.zero, hne, fun ⟨c, hc_pos, hc⟩ ↦ ?_⟩
  let z : PrimalDualSpace 0 1 1 := mkPD011 (c + 1) 0
  have hz_dom : z ∈ primalDualDomain 0 1 1 :=
    mem_primalDualDomain_iff.mpr fun i ↦ by
      fin_cases i
      change 0 ≤ c + 1
      linarith
  have hinf_ge : c + 1 ≤ Metric.infDist z (MonotoneOperator.zeroSet (saddleOperator H g A b)) := by
    refine (Metric.le_infDist hne).mpr fun u hu ↦ ?_
    rw [dist_eq_norm]
    have hcoord : (WithLp.fst (z - u)).ofLp (Sum.inr 0) = c + 1 := by
      change (WithLp.fst z).ofLp (Sum.inr 0) - (WithLp.fst u).ofLp (Sum.inr 0) = c + 1
      rw [hzero_primal u hu, sub_zero]
      rfl
    have habs := abs_fst_inr_le_norm_pd011 (z - u)
    rwa [hcoord, abs_of_pos (by linarith)] at habs
  have hres : naturalResidual H g A b z = mkPD011 1 0 := by
    rw [naturalResidual_apply, hsaddle]
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply PiLp.ext; rintro (i | i)
      · exact i.elim0
      · fin_cases i
        change (c + 1) - max 0 ((c + 1) - 1) = 1
        rw [max_eq_right (by linarith)]; ring
    · apply PiLp.ext; intro j; fin_cases j; simp [z, mkPD011]
  have hnorm_res : ‖naturalResidual H g A b z‖ = 1 := by
    rw [hres, norm_mkPD011_zero, abs_one]
  have hcz := hc z hz_dom
  rw [hnorm_res, mul_one] at hcz
  linarith

/-- Counterexample on $d_{\mathrm{free}} = 0, d_{\mathrm{pos}} = 1, m = 1$ ($1 \le m \le d$)
showing that the unprojected subdifferential residual $\mathrm{dist}(0, S_k(z))$ cannot be bounded
by a multiple of $\|r_k(z)\|$ on $D$. -/
theorem exists_counterexample_unprojected_subdiff_residual :
    ∃ (H : Matrix (Fin 0 ⊕ Fin 1) (Fin 0 ⊕ Fin 1) ℝ)
      (g : PrimalSpace 0 1)
      (A : Matrix (Fin 1) (Fin 0 ⊕ Fin 1) ℝ)
      (b : DualSpace 1)
      (ρ δ : ℝ)
      (z₀ : PrimalDualSpace 0 1 1),
      H.PosSemidef ∧ 0 < ρ ∧ 0 < δ ∧
      z₀ ∈ primalDualDomain 0 1 1 ∧
      (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty ∧
      (∀ ε > (0 : ℝ), ∃ zε ∈ primalDualDomain 0 1 1,
        Metric.infDist 0 (subproblemOperator H g A b ρ δ z₀ zε) = 1 + ε ∧
        ‖regNaturalResidual H g A b ρ δ z₀ zε‖ = ε) ∧
      ¬ ∃ τ₁ > 0, ∀ z ∈ primalDualDomain 0 1 1,
        Metric.infDist 0 (subproblemOperator H g A b ρ δ z₀ z) ≤
          τ₁ * ‖regNaturalResidual H g A b ρ δ z₀ z‖ := by
  let H : Matrix (Fin 0 ⊕ Fin 1) (Fin 0 ⊕ Fin 1) ℝ := 0
  let g : PrimalSpace 0 1 := WithLp.toLp 2 (Sum.elim Fin.elim0 (fun _ : Fin 1 ↦ (1 : ℝ)))
  let A : Matrix (Fin 1) (Fin 0 ⊕ Fin 1) ℝ := 0
  let b : DualSpace 1 := 0
  have hsaddle : ∀ u : PrimalDualSpace 0 1 1, saddleAffineMap H g A b u = mkPD011 1 0 := fun u ↦ by
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply PiLp.ext; rintro (i | i)
      · exact i.elim0
      · fin_cases i; simp [saddleAffineMap_apply, H, g, A, mkPD011]
    · apply PiLp.ext; intro j; fin_cases j; simp [saddleAffineMap_apply, A, b, mkPD011]
  have hzero_mem : (0 : PrimalDualSpace 0 1 1) ∈
      MonotoneOperator.zeroSet (saddleOperator H g A b) := by
    rw [mem_zeroSet_saddleOperator_iff_vi, hsaddle, mem_convexNormalCone_primalDualDomain_iff]
    refine ⟨fun _ ↦ le_rfl, fun i ↦ i.elim0,
      fun i ↦ ⟨fun h ↦ absurd h (by norm_num),
        fun _ ↦ by rw [Subsingleton.elim i 0]; norm_num [mkPD011]⟩,
      fun j ↦ by fin_cases j; simp [mkPD011]⟩
  have hreg : ∀ u : PrimalDualSpace 0 1 1, regMetricOp 0 1 1 1 1 u = u := fun u ↦ by
    rw [regMetricOp_apply]
    apply WithLp.ofLp_injective 2; apply Prod.ext
    · apply PiLp.ext; rintro (i | i)
      · exact i.elim0
      · fin_cases i; simp
    · apply PiLp.ext; intro j; fin_cases j; simp
  have hwit : ∀ ε : ℝ, 0 < ε →
      mkPD011 ε 0 ∈ primalDualDomain 0 1 1 ∧
      Metric.infDist 0 (subproblemOperator H g A b 1 1 0 (mkPD011 ε 0)) = 1 + ε ∧
      ‖regNaturalResidual H g A b 1 1 0 (mkPD011 ε 0)‖ = ε := by
    intro ε hε
    refine ⟨mem_primalDualDomain_iff.mpr fun i ↦ by fin_cases i; exact hε.le, ?_, ?_⟩
    · have hset : subproblemOperator H g A b 1 1 0 (mkPD011 ε 0) = {mkPD011 (1 + ε) 0} := by
        ext w
        rw [Set.mem_singleton_iff, mem_subproblemOperator_iff, mem_saddleOperator_iff,
          sub_zero, hreg, hsaddle, mem_convexNormalCone_primalDualDomain_iff]
        constructor
        · rintro ⟨_, _, hinr, hdual⟩
          have hwx := (hinr 0).1 (by simpa [mkPD011] using hε)
          have hwy := hdual 0
          rw [eq_mkPD011 w]
          congr 1
          · change w.ofLp.1 (Sum.inr 0) - ε - 1 = 0 at hwx; linarith
          · change w.ofLp.2 0 - 0 - 0 = 0 at hwy; linarith
        · rintro rfl
          exact ⟨fun i ↦ by fin_cases i; exact hε.le, fun i ↦ i.elim0,
            fun i ↦ ⟨fun _ ↦ by change (1 + ε) - ε - 1 = 0; ring,
              fun h ↦ by
                rw [Subsingleton.elim i 0] at h
                exact absurd h (by simpa [mkPD011] using hε.ne')⟩,
            fun j ↦ by fin_cases j; simp [mkPD011]⟩
      rw [hset, Metric.infDist_singleton, dist_zero_left, norm_mkPD011_zero,
        abs_of_pos (by linarith)]
    · have hres : regNaturalResidual H g A b 1 1 0 (mkPD011 ε 0) = mkPD011 ε 0 := by
        rw [regNaturalResidual_apply, sub_zero, hreg, hsaddle]
        apply WithLp.ofLp_injective 2; apply Prod.ext
        · apply PiLp.ext; rintro (i | i)
          · exact i.elim0
          · fin_cases i
            change ε - max 0 (ε - (1 + ε)) = ε
            rw [max_eq_left (by linarith), sub_zero]
        · apply PiLp.ext; intro j; fin_cases j; simp [mkPD011]
      rw [hres, norm_mkPD011_zero, abs_of_pos hε]
  refine ⟨H, g, A, b, 1, 1, 0, Matrix.PosSemidef.zero, zero_lt_one, zero_lt_one,
    zero_mem_primalDualDomain 0 1 1, ⟨0, hzero_mem⟩,
    fun ε hε ↦ ⟨mkPD011 ε 0, hwit ε hε⟩, fun ⟨τ₁, hτ₁, hbound⟩ ↦ ?_⟩
  obtain ⟨hzε, hinf, hres⟩ := hwit (1 / (τ₁ + 1)) (by positivity)
  have hle := hbound (mkPD011 (1 / (τ₁ + 1)) 0) hzε
  rw [hinf, hres] at hle
  have hmul : τ₁ * (1 / (τ₁ + 1)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]; linarith
  have hpos : 0 ≤ 1 / (τ₁ + 1) := by positivity
  linarith

/-- Non-degenerate joint-hypothesis witness on `PrimalDualSpace 1 1 1` ($d = 2, m = 1$,
$H = I_2 \neq 0$, $A = [1 \; 1] \neq 0$, $\rho = \delta = 1$, $\sigma_r = 1/2$, $\mathrm{tol} > 0$)
inhabiting all hypotheses of `algorithm1_stopping_implies_criterionB` and
`algorithm1_outer_loop_terminates` with a non-constant iterate sequence starting outside
$T_{\mathcal{L}}^{-1}(0)$ (`z 0 ≠ z 1`). -/
theorem exists_nondegenerate_algorithm1_witness (tol : ℝ) (htol : 0 < tol) :
    ∃ (H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (g : PrimalSpace 1 1)
      (A : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
      (b : DualSpace 1)
      (ρ δ σr : ℝ)
      (z : ℕ → PrimalDualSpace 1 1 1),
      H.PosSemidef ∧ H ≠ 0 ∧ A ≠ 0 ∧
      0 < ρ ∧ 0 < δ ∧ σr ∈ Set.Ioo (0 : ℝ) 1 ∧
      (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty ∧
      z 0 ∉ MonotoneOperator.zeroSet (saddleOperator H g A b) ∧
      z 0 ≠ z 1 ∧
      (∀ k : ℕ,
        ‖regNaturalResidual H g A b ρ δ (z k) (z (k + 1))‖ ≤
          (min ρ δ / (min ρ δ + 2 + ‖saddleLinearMap H A + regMetricOp 1 1 1 ρ δ‖)) *
            σr ^ k * min 1 ‖z (k + 1) - z k‖) ∧
      InexactCriterionB H g A b ρ δ z (fun k ↦ σr ^ k) ∧
      Tendsto (fun k ↦ ‖naturalResidual H g A b (z k)‖) atTop (𝓝 0) ∧
      ∃ K : ℕ, ‖naturalResidual H g A b (z K)‖ ≤ tol := by
  let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
  let g : PrimalSpace 1 1 :=
    WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
  let A : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.of (fun _ : Fin 1 ↦ Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
  let b : DualSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let xStar : PrimalSpace 1 1 :=
    WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)))
  let yStar : DualSpace 1 := 0
  let sStar : Fin 1 → ℝ := fun _ ↦ 1
  let zStar : PrimalDualSpace 1 1 1 := WithLp.toLp 2 (xStar, yStar)
  obtain ⟨hH, hkkt, _, _⟩ := benchmark_mixedQP_kkt_and_proxFixedPt
  have hH_ne : H ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
    norm_num [H] at h0
  have hA_ne : A ≠ 0 := fun h ↦ by
    have h0 := congrFun (congrFun h 0) (Sum.inl 0)
    norm_num [A] at h0
  have hΛ : (MonotoneOperator.zeroSet (saddleOperator H g A b)).Nonempty :=
    ⟨zStar, (mem_zeroSet_saddleOperator_iff_exists_kkt H g A b zStar).mpr ⟨sStar, hkkt⟩⟩
  have hσr : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let z : ℕ → PrimalDualSpace 1 1 1 := fun k ↦ (saddleProxOp H g A b 1 1)^[k] 0
  have hz_step : ∀ k : ℕ, z (k + 1) = saddleProxOp H g A b 1 1 (z k) := fun k ↦
    Function.iterate_succ_apply' (saddleProxOp H g A b 1 1) k 0
  have hz0_not_mem : z 0 ∉ MonotoneOperator.zeroSet (saddleOperator H g A b) := by
    intro h0
    obtain ⟨s, hkkt0⟩ := (mem_zeroSet_saddleOperator_iff_exists_kkt H g A b (z 0)).mp h0
    have hp_eq := ((isQPPrimalDualKKT_iff H g A b (z 0).ofLp.1 (z 0).ofLp.2 s).mp hkkt0).1
    have hrow : (A *ᵥ (0 : Fin 1 ⊕ Fin 1 → ℝ)) 0 = (1 : ℝ) := congrFun hp_eq 0
    simp at hrow
  have hz0_ne_z1 : z 0 ≠ z 1 := by
    intro heq
    have hfix : saddleProxOp H g A b 1 1 (z 0) = z 0 := (hz_step 0).symm.trans heq.symm
    exact hz0_not_mem ((isFixedPt_saddleProxOp_iff hH g A b zero_lt_one zero_lt_one (z 0)).mp hfix)
  have hstop : ∀ k : ℕ,
      ‖regNaturalResidual H g A b 1 1 (z k) (z (k + 1))‖ ≤
        (min 1 1 / (min 1 1 + 2 + ‖saddleLinearMap H A + regMetricOp 1 1 1 1 1‖)) *
          (1 / 2 : ℝ) ^ k * min 1 ‖z (k + 1) - z k‖ := fun k ↦ by
    have hr0 : regNaturalResidual H g A b 1 1 (z k) (z (k + 1)) = 0 :=
      (regNaturalResidual_eq_zero_iff hH g A b zero_lt_one zero_lt_one (z k) (z (k + 1))).mpr
        (hz_step k)
    rw [hr0, norm_zero]
    have hmin_nn : 0 ≤ min (1 : ℝ) ‖z (k + 1) - z k‖ := le_min zero_le_one (norm_nonneg _)
    positivity
  obtain ⟨hB, hres, hterm⟩ := algorithm1_outer_loop_terminates hH g A b zero_lt_one zero_lt_one
    htol hσr hΛ hstop
  exact ⟨H, g, A, b, 1, 1, 1 / 2, z, hH, hH_ne, hA_ne, zero_lt_one, zero_lt_one, hσr, hΛ,
    hz0_not_mem, hz0_ne_z1, hstop, hB, hres, hterm⟩

end NaturalResiduals

end Papers.arxiv_2205_01775

end
