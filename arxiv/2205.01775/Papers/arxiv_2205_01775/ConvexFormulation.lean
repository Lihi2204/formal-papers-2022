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

public import PaperLib.Optimization.MonotoneOperator.PreconditionedProximalPoint
public import PaperLib.Optimization.MonotoneOperator.PolyhedralMultifunction
public import PaperLib.Optimization.VariationalAnalysis.NormalCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Hermitian

/-!
# Convex Formulation and Proximal Point Operator for Quadratic Programming

Convex primal-dual formulation, polyhedral boundary and normal-cone geometry, maximal
monotonicity of the KKT saddle operator, and the preconditioned proximal point resolvent for
convex quadratic programs (`arXiv:2205.01775v1`, proved under standard Lean axioms).

## Main declarations

- Primal-dual spaces, objective, Lagrangian, and domain: `PrimalSpace`, `DualSpace`,
  `PrimalDualSpace`, `qpObjective`, `qpDualObjective`, `qpLagrangian`, `nonnegOrthant`,
  `primalDualDomain`, `zero_mem_primalDualDomain`.
- Boundary and polyhedral structure: `primalDualSplitEquiv`,
  `frontier_primalDualDomain_image_eq`, `mem_frontier_primalDualDomain_iff`,
  `isClosed_nonnegOrthant`, `mem_frontier_nonnegOrthant_iff`,
  `isConvexPolyhedron_primalDualDomain`, `isClosed_primalDualDomain`, `convex_primalDualDomain`,
  `nonempty_primalDualDomain`, `mem_convexNormalCone_primalDualDomain_iff`.
- Saddle sub-differential operator, variational inequality, and KKT optimality: `saddleLinearMap`,
  `saddleAffineMap`, `saddleOperator`, `mem_zeroSet_saddleOperator_iff_vi`,
  `mem_zeroSet_saddleOperator_iff_inner`, `IsQPPrimalDualKKT`,
  `isQPPrimalDualKKT_of_mem_zeroSet_saddleOperator`, `mem_zeroSet_saddleOperator_iff_exists_kkt`,
  `qpDualObjective_le_qpObjective`, `qpDualObjective_eq_qpObjective_of_isQPPrimalDualKKT`,
  `isMinOn_qpObjective_of_isQPPrimalDualKKT`, `isSaddlePoint_qpLagrangian_of_isQPPrimalDualKKT`,
  `mem_zeroSet_saddleOperator_iff_isSaddlePoint`.
- Maximal monotonicity, polyhedrality, and solution-set geometry:
  `isMaximalMonotone_saddleOperator`, `isClosed_zeroSet_saddleOperator`,
  `convex_zeroSet_saddleOperator`, `isPolyhedralMultifunction_saddleOperator`.
- Preconditioned proximal point operator: `regMetricOp`, `isMetricOperator_regMetricOp`,
  `saddleProxOp`, `existsUnique_saddleProxOp`, `eq_saddleProxOp_iff_regSaddle`,
  `eq_saddleProxOp_iff_regVI`, `eq_saddleProxOp_iff_regVI_matrix`,
  `isFixedPt_saddleProxOp_iff`, `firm_nonexpansive_saddleProxOp`,
  `metricNorm_saddleProxOp_sub_le`, `norm_saddleProxOp_sub_le`,
  `benchmark_mixedQP_kkt_and_proxFixedPt`.

## Source correspondence

- `Reg_Aug_IPM.tex`, Section 1 (`\eqref{eq:QP_problem}`, `\eqref{eq:general_KKT}`, lines 133–175):
  `PrimalSpace`, `DualSpace`, `PrimalDualSpace`, `qpObjective`, `IsQPPrimalDualKKT`,
  `qpDualObjective_le_qpObjective`, `isMinOn_qpObjective_of_isQPPrimalDualKKT`.
- `Reg_Aug_IPM.tex`, Section 2 (`\eqref{eq:Lag_convex_for}`, Lemma 1 `\label{lem:boundary}`,
  `\eqref{eq:saddle_sub_diff}`, `\eqref{eq:var_formulation}`, lines 208–270):
  `qpLagrangian`, `primalDualDomain`, `frontier_primalDualDomain_image_eq`,
  `mem_convexNormalCone_primalDualDomain_iff`, `saddleOperator`,
  `mem_zeroSet_saddleOperator_iff_exists_kkt`, `isMaximalMonotone_saddleOperator`,
  `isPolyhedralMultifunction_saddleOperator`.
- `Reg_Aug_IPM.tex`, Section 2.1 (`\eqref{eq:PPM_TL}`–`\eqref{eq:Reg_var_formulation}`,
  lines 272–316): `regMetricOp`, `saddleProxOp`, `existsUnique_saddleProxOp`,
  `eq_saddleProxOp_iff_regSaddle`, `eq_saddleProxOp_iff_regVI_matrix`,
  `firm_nonexpansive_saddleProxOp`, `norm_saddleProxOp_sub_le` (the regularized QP `(RP)`,
  `\eqref{eq:QP_R_problem}`, is formalized in `PrimalDualIPM.lean`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_01775

open Filter Set Topology
open scoped InnerProductSpace Matrix

/-! ### Primal-Dual Spaces, Objective, Lagrangian, and Constraint Domain -/

section SpacesAndObjectives

/-- The primal Euclidean space $\mathbb{R}^{\bar{d} + (d - \bar{d})}$ partitioned into `dFree`
unconstrained coordinates and `dPos` nonnegative coordinates. -/
abbrev PrimalSpace (dFree dPos : ℕ) : Type :=
  EuclideanSpace ℝ (Fin dFree ⊕ Fin dPos)

/-- The dual Euclidean space $\mathbb{R}^m$ of equality-constraint multipliers. -/
abbrev DualSpace (m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin m)

/-- The primal-dual $L^2$ Hilbert product space $\mathbb{R}^d \times \mathbb{R}^m$. -/
abbrev PrimalDualSpace (dFree dPos m : ℕ) : Type :=
  WithLp 2 (PrimalSpace dFree dPos × DualSpace m)

/-- The quadratic programming primal objective
$f(\mathbf{x}) = \frac{1}{2} \mathbf{x}^T H \mathbf{x} + \mathbf{g}^T \mathbf{x}$. -/
noncomputable def qpObjective {dFree dPos : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) (x : PrimalSpace dFree dPos) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ + ⟪g, x⟫_ℝ

/-- Definitional unfolding of `qpObjective`. -/
theorem qpObjective_def {dFree dPos : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos) :
    qpObjective H g = fun x ↦ (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ + ⟪g, x⟫_ℝ := by
  rfl

/-- Evaluation formula for `qpObjective`. -/
@[simp, grind =]
theorem qpObjective_apply {dFree dPos : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g x : PrimalSpace dFree dPos) :
    qpObjective H g x = (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ + ⟪g, x⟫_ℝ := by
  rfl

/-- The quadratic programming dual objective
$\mathbf{b}^T \mathbf{y} - \frac{1}{2} \mathbf{x}^T H \mathbf{x}$. -/
noncomputable def qpDualObjective {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (x : PrimalSpace dFree dPos) (y : DualSpace m) : ℝ :=
  ⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ

/-- Definitional unfolding of `qpDualObjective`. -/
theorem qpDualObjective_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    qpDualObjective H b = fun x y ↦ ⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ := by
  rfl

/-- Evaluation formula for `qpDualObjective`. -/
@[simp, grind =]
theorem qpDualObjective_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) (x : PrimalSpace dFree dPos) (y : DualSpace m) :
    qpDualObjective H b x y = ⟪b, y⟫_ℝ - (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ := by
  rfl

/-- The smooth Lagrangian function
$\mathcal{L}_0(\mathbf{x}, \mathbf{y}) = f(\mathbf{x}) - \mathbf{y}^T(A\mathbf{x} - \mathbf{b})$
on `PrimalSpace dFree dPos × DualSpace m`. -/
noncomputable def qpLagrangian {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) : ℝ :=
  qpObjective H g x - ⟪y, A.toEuclideanLin x - b⟫_ℝ

/-- Definitional unfolding of `qpLagrangian`. -/
theorem qpLagrangian_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    qpLagrangian H g A b = fun x y ↦ qpObjective H g x - ⟪y, A.toEuclideanLin x - b⟫_ℝ := by
  rfl

/-- Evaluation formula for `qpLagrangian`. -/
@[simp, grind =]
theorem qpLagrangian_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (x : PrimalSpace dFree dPos) (y : DualSpace m) :
    qpLagrangian H g A b x y = qpObjective H g x - ⟪y, A.toEuclideanLin x - b⟫_ℝ := by
  rfl

/-- The nonnegative orthant $\mathbb{R}_{\ge 0}^{d - \bar{d}}$ in `EuclideanSpace ℝ (Fin dPos)`. -/
def nonnegOrthant (dPos : ℕ) : Set (EuclideanSpace ℝ (Fin dPos)) :=
  {u | ∀ i : Fin dPos, 0 ≤ u i}

/-- Definitional unfolding of `nonnegOrthant`. -/
theorem nonnegOrthant_def (dPos : ℕ) :
    nonnegOrthant dPos = {u : EuclideanSpace ℝ (Fin dPos) | ∀ i : Fin dPos, 0 ≤ u i} := by
  rfl

/-- Membership characterization for `nonnegOrthant`. -/
@[simp, grind =]
theorem mem_nonnegOrthant_iff {dPos : ℕ} {u : EuclideanSpace ℝ (Fin dPos)} :
    u ∈ nonnegOrthant dPos ↔ ∀ i : Fin dPos, 0 ≤ u i :=
  Iff.rfl

/-- The closed convex primal-dual constraint set
$D = \mathbb{R}^{\bar{d}} \times \mathbb{R}_{\ge 0}^{d - \bar{d}} \times \mathbb{R}^m$
in `PrimalDualSpace dFree dPos m`. -/
def primalDualDomain (dFree dPos m : ℕ) : Set (PrimalDualSpace dFree dPos m) :=
  {z | ∀ i : Fin dPos, 0 ≤ z.ofLp.1 (Sum.inr i)}

/-- Definitional unfolding of `primalDualDomain`. -/
theorem primalDualDomain_def (dFree dPos m : ℕ) :
    primalDualDomain dFree dPos m =
      {z : PrimalDualSpace dFree dPos m | ∀ i : Fin dPos, 0 ≤ z.ofLp.1 (Sum.inr i)} := by
  rfl

/-- Membership characterization for `primalDualDomain`. -/
@[simp, grind =]
theorem mem_primalDualDomain_iff {dFree dPos m : ℕ} {z : PrimalDualSpace dFree dPos m} :
    z ∈ primalDualDomain dFree dPos m ↔ ∀ i : Fin dPos, 0 ≤ z.ofLp.1 (Sum.inr i) :=
  Iff.rfl

/-- The origin belongs to `primalDualDomain dFree dPos m`. -/
theorem zero_mem_primalDualDomain (dFree dPos m : ℕ) :
    (0 : PrimalDualSpace dFree dPos m) ∈ primalDualDomain dFree dPos m := by
  simp

end SpacesAndObjectives

/-! ### Boundary Characterization, Polyhedrality, and Normal Cone of $D$ -/

section DomainGeometry

private lemma continuous_splitToFun (dFree dPos m : ℕ) :
    Continuous (fun z : PrimalDualSpace dFree dPos m ↦
      (WithLp.toLp 2 (fun i : Fin dFree ↦ z.ofLp.1 (Sum.inl i)),
       WithLp.toLp 2 (fun i : Fin dPos ↦ z.ofLp.1 (Sum.inr i)),
       z.ofLp.2)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalSpace dFree dPos) (DualSpace m)
  let eSum := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dFree ⊕ Fin dPos ↦ ℝ)
  let eFree := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dFree ↦ ℝ)).symm
  let ePos := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dPos ↦ ℝ)).symm
  have h1 : Continuous (fun z : PrimalDualSpace dFree dPos m ↦
      WithLp.toLp 2 (fun i : Fin dFree ↦ z.ofLp.1 (Sum.inl i))) :=
    eFree.continuous.comp (continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp
      (eSum.continuous.comp (continuous_fst.comp e.continuous)))
  have h2 : Continuous (fun z : PrimalDualSpace dFree dPos m ↦
      WithLp.toLp 2 (fun i : Fin dPos ↦ z.ofLp.1 (Sum.inr i))) :=
    ePos.continuous.comp (continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp
      (eSum.continuous.comp (continuous_fst.comp e.continuous)))
  have h3 : Continuous (fun z : PrimalDualSpace dFree dPos m ↦ z.ofLp.2) :=
    continuous_snd.comp e.continuous
  exact h1.prodMk (h2.prodMk h3)

private lemma continuous_splitInvFun (dFree dPos m : ℕ) :
    Continuous (fun w :
      EuclideanSpace ℝ (Fin dFree) × EuclideanSpace ℝ (Fin dPos) × EuclideanSpace ℝ (Fin m) ↦
        (WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim w.1 w.2.1), w.2.2) :
          PrimalDualSpace dFree dPos m)) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalSpace dFree dPos) (DualSpace m)).symm
  let eSum := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dFree ⊕ Fin dPos ↦ ℝ)).symm
  let eFree := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dFree ↦ ℝ)
  let ePos := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dPos ↦ ℝ)
  have hp : Continuous (fun w :
      EuclideanSpace ℝ (Fin dFree) × EuclideanSpace ℝ (Fin dPos) × EuclideanSpace ℝ (Fin m) ↦
        (WithLp.toLp 2 (Sum.elim w.1 w.2.1) : PrimalSpace dFree dPos)) := by
    refine eSum.continuous.comp (continuous_pi fun k ↦ ?_)
    rcases k with i | i
    · exact (continuous_apply i).comp (eFree.continuous.comp continuous_fst)
    · exact (continuous_apply i).comp (ePos.continuous.comp (continuous_fst.comp continuous_snd))
  exact e.continuous.comp (hp.prodMk (continuous_snd.comp continuous_snd))

/-- Canonical continuous linear equivalence splitting `PrimalDualSpace dFree dPos m` into its
unconstrained primal block, nonnegative primal block, and dual block. -/
noncomputable def primalDualSplitEquiv (dFree dPos m : ℕ) :
    PrimalDualSpace dFree dPos m ≃L[ℝ]
      EuclideanSpace ℝ (Fin dFree) × EuclideanSpace ℝ (Fin dPos) × EuclideanSpace ℝ (Fin m) where
  toFun z :=
    (WithLp.toLp 2 (fun i ↦ z.ofLp.1 (Sum.inl i)),
     WithLp.toLp 2 (fun i ↦ z.ofLp.1 (Sum.inr i)),
     z.ofLp.2)
  invFun w := WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim w.1 w.2.1), w.2.2)
  left_inv z := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · ext k
      rcases k with i | i <;> rfl
    · rfl
  right_inv w := rfl
  map_add' z₁ z₂ := rfl
  map_smul' c z := rfl
  continuous_toFun := by exact continuous_splitToFun dFree dPos m
  continuous_invFun := by exact continuous_splitInvFun dFree dPos m

/-- Definitional unfolding of `primalDualSplitEquiv`. -/
theorem primalDualSplitEquiv_def (dFree dPos m : ℕ) :
    primalDualSplitEquiv dFree dPos m =
      { toFun := fun z ↦
          (WithLp.toLp 2 (fun i ↦ z.ofLp.1 (Sum.inl i)),
           WithLp.toLp 2 (fun i ↦ z.ofLp.1 (Sum.inr i)),
           z.ofLp.2)
        invFun := fun w ↦ WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim w.1 w.2.1), w.2.2)
        left_inv := fun z ↦ by
          apply WithLp.ofLp_injective
          apply Prod.ext
          · ext k; rcases k with i | i <;> rfl
          · rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        continuous_toFun := by exact continuous_splitToFun dFree dPos m
        continuous_invFun := by exact continuous_splitInvFun dFree dPos m } := by
  rfl

/-- Evaluation formula for `primalDualSplitEquiv`. -/
@[simp, grind =]
theorem primalDualSplitEquiv_apply (dFree dPos m : ℕ) (z : PrimalDualSpace dFree dPos m) :
    primalDualSplitEquiv dFree dPos m z =
      (WithLp.toLp 2 (fun i ↦ z.ofLp.1 (Sum.inl i)),
       WithLp.toLp 2 (fun i ↦ z.ofLp.1 (Sum.inr i)),
       z.ofLp.2) := by
  rfl

/-- Evaluation formula for `(primalDualSplitEquiv dFree dPos m).symm`. -/
@[simp, grind =]
theorem primalDualSplitEquiv_symm_apply (dFree dPos m : ℕ)
    (w : EuclideanSpace ℝ (Fin dFree) × EuclideanSpace ℝ (Fin dPos) × EuclideanSpace ℝ (Fin m)) :
    (primalDualSplitEquiv dFree dPos m).symm w =
      WithLp.toLp 2 (WithLp.toLp 2 (Sum.elim w.1 w.2.1), w.2.2) := by
  rfl

private lemma primalDualSplitEquiv_image_domain (dFree dPos m : ℕ) :
    primalDualSplitEquiv dFree dPos m '' primalDualDomain dFree dPos m =
      (Set.univ : Set (EuclideanSpace ℝ (Fin dFree))) ×ˢ
        (nonnegOrthant dPos ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) := by
  ext ⟨uFree, uPos, y⟩
  simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, and_true]
  refine ⟨fun ⟨z, hz, hzw⟩ ↦ ?_, fun hu ↦
    ⟨(primalDualSplitEquiv dFree dPos m).symm (uFree, uPos, y), ?_,
      (primalDualSplitEquiv dFree dPos m).apply_symm_apply _⟩⟩
  · have hz_eq := (primalDualSplitEquiv dFree dPos m).eq_symm_apply.mpr hzw
    subst hz_eq
    simpa [mem_primalDualDomain_iff, mem_nonnegOrthant_iff] using hz
  · simpa [mem_primalDualDomain_iff, mem_nonnegOrthant_iff] using hu

/-- Topological boundary factorization of the primal-dual constraint set:
$\mathcal{B}(D) = \mathbb{R}^{\bar{d}} \times \mathcal{B}(\mathbb{R}_{\ge 0}^{d - \bar{d}}) \times
\mathbb{R}^m$. -/
theorem frontier_primalDualDomain_image_eq (dFree dPos m : ℕ) :
    primalDualSplitEquiv dFree dPos m '' frontier (primalDualDomain dFree dPos m) =
      (Set.univ : Set (EuclideanSpace ℝ (Fin dFree))) ×ˢ
        (frontier (nonnegOrthant dPos) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin m)))) := by
  have hhomeo :
      primalDualSplitEquiv dFree dPos m '' frontier (primalDualDomain dFree dPos m) =
        frontier (primalDualSplitEquiv dFree dPos m '' primalDualDomain dFree dPos m) :=
    (primalDualSplitEquiv dFree dPos m).toHomeomorph.image_frontier (primalDualDomain dFree dPos m)
  rw [hhomeo, primalDualSplitEquiv_image_domain, frontier_prod_eq, frontier_prod_eq]
  simp

/-- Coordinate membership characterization of `frontier (primalDualDomain dFree dPos m)`: a point
lies on the boundary of $D$ if and only if its nonnegative primal block lies on the boundary of
`nonnegOrthant dPos`. -/
theorem mem_frontier_primalDualDomain_iff (dFree dPos m : ℕ)
    (z : PrimalDualSpace dFree dPos m) :
    z ∈ frontier (primalDualDomain dFree dPos m) ↔
      (WithLp.toLp 2 (fun i : Fin dPos ↦ z.ofLp.1 (Sum.inr i)) : EuclideanSpace ℝ (Fin dPos)) ∈
        frontier (nonnegOrthant dPos) := by
  have himg := Set.ext_iff.mp (frontier_primalDualDomain_image_eq dFree dPos m)
    (primalDualSplitEquiv dFree dPos m z)
  rw [(primalDualSplitEquiv dFree dPos m).injective.mem_set_image] at himg
  simpa using himg

/-- The nonnegative orthant `nonnegOrthant dPos` is closed in `EuclideanSpace ℝ (Fin dPos)`. -/
theorem isClosed_nonnegOrthant (dPos : ℕ) : IsClosed (nonnegOrthant dPos) := by
  rw [nonnegOrthant_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin dPos ↦ ℝ) i)

/-- Explicit boundary characterization of `nonnegOrthant dPos`: a point lies on
`frontier (nonnegOrthant dPos)` iff all its coordinates are nonnegative and at least one
coordinate vanishes. -/
theorem mem_frontier_nonnegOrthant_iff (dPos : ℕ) (u : EuclideanSpace ℝ (Fin dPos)) :
    u ∈ frontier (nonnegOrthant dPos) ↔
      (∀ i : Fin dPos, 0 ≤ u i) ∧ ∃ i : Fin dPos, u i = 0 := by
  rw [frontier_eq_closure_inter_closure, (isClosed_nonnegOrthant dPos).closure_eq,
    Set.mem_inter_iff, mem_nonnegOrthant_iff, and_congr_right_iff]
  intro hu
  constructor
  · intro hu_compl
    by_contra hno
    push Not at hno
    have hpos : ∀ i : Fin dPos, 0 < u i := fun i ↦ lt_of_le_of_ne (hu i) (Ne.symm (hno i))
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin dPos) | ∀ i : Fin dPos, 0 < v i} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin dPos ↦ ℝ) i)
    have hmem_nhds : nonnegOrthant dPos ∈ 𝓝 u :=
      Filter.mem_of_superset (hopen.mem_nhds hpos) fun v hv i ↦ (hv i).le
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.mp hu_compl (nonnegOrthant dPos) hmem_nhds
    exact hw2 hw1
  · rintro ⟨i₀, hi₀⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let v : EuclideanSpace ℝ (Fin dPos) := u - (ε / 2) • EuclideanSpace.single i₀ 1
    have hv_norm : dist v u < ε := by
      rw [dist_eq_norm, show v - u = -((ε / 2) • EuclideanSpace.single i₀ (1 : ℝ)) by
        dsimp [v]; abel]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin dPos)).1 i₀, mul_one]
      exact half_lt_self hε
    refine ⟨v, hball hv_norm, fun hv_mem ↦ ?_⟩
    have hvi₀ : v i₀ = -(ε / 2) := by
      simp [v, hi₀]
    linarith [hv_mem i₀]

private noncomputable def coordInrFunctional (dFree dPos m : ℕ) (i : Fin dPos) :
    PrimalDualSpace dFree dPos m →ᴬ[ℝ] ℝ :=
  (-innerSL ℝ (WithLp.toLp 2 (EuclideanSpace.single (Sum.inr i) (1 : ℝ), (0 : DualSpace m)))
    ).toContinuousAffineMap

private lemma coordInrFunctional_apply (dFree dPos m : ℕ) (i : Fin dPos)
    (z : PrimalDualSpace dFree dPos m) :
    coordInrFunctional dFree dPos m i z = -z.ofLp.1 (Sum.inr i) := by
  simp [coordInrFunctional, WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]

/-- The primal-dual constraint set `primalDualDomain dFree dPos m` is a convex polyhedron. -/
theorem isConvexPolyhedron_primalDualDomain (dFree dPos m : ℕ) :
    TauCeti.IsConvexPolyhedron (primalDualDomain dFree dPos m) := by
  convert TauCeti.isConvexPolyhedron_setOf_forall (coordInrFunctional dFree dPos m) using 1
  ext z
  simp [coordInrFunctional_apply]

/-- The primal-dual constraint set `primalDualDomain dFree dPos m` is closed. -/
theorem isClosed_primalDualDomain (dFree dPos m : ℕ) :
    IsClosed (primalDualDomain dFree dPos m) :=
  (isConvexPolyhedron_primalDualDomain dFree dPos m).isClosed

/-- The primal-dual constraint set `primalDualDomain dFree dPos m` is convex. -/
theorem convex_primalDualDomain (dFree dPos m : ℕ) :
    Convex ℝ (primalDualDomain dFree dPos m) :=
  (isConvexPolyhedron_primalDualDomain dFree dPos m).convex

/-- The primal-dual constraint set `primalDualDomain dFree dPos m` is nonempty. -/
theorem nonempty_primalDualDomain (dFree dPos m : ℕ) :
    (primalDualDomain dFree dPos m).Nonempty :=
  ⟨0, zero_mem_primalDualDomain dFree dPos m⟩

private lemma inner_primalDualSpace_eq {dFree dPos m : ℕ}
    (w u : PrimalDualSpace dFree dPos m) :
    ⟪w, u⟫_ℝ =
      (∑ i : Fin dFree, w.ofLp.1 (Sum.inl i) * u.ofLp.1 (Sum.inl i)) +
      (∑ i : Fin dPos, w.ofLp.1 (Sum.inr i) * u.ofLp.1 (Sum.inr i)) +
      (∑ j : Fin m, w.ofLp.2 j * u.ofLp.2 j) := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_sum_type]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm, add_assoc]

private lemma inner_primal_single_le_zero {dFree dPos m : ℕ}
    {z w : PrimalDualSpace dFree dPos m}
    (hnorm : ∀ u ∈ primalDualDomain dFree dPos m, ⟪w, u - z⟫_ℝ ≤ 0)
    (k : Fin dFree ⊕ Fin dPos) (r : ℝ)
    (hu : z + WithLp.toLp 2 (EuclideanSpace.single k r, 0) ∈ primalDualDomain dFree dPos m) :
    r * w.ofLp.1 k ≤ 0 := by
  have hle := hnorm (z + WithLp.toLp 2 (EuclideanSpace.single k r, 0)) hu
  rw [add_sub_cancel_left, WithLp.prod_inner_apply] at hle
  change ⟪w.ofLp.1, EuclideanSpace.single k r⟫_ℝ + ⟪w.ofLp.2, (0 : DualSpace m)⟫_ℝ ≤ 0 at hle
  rw [inner_zero_right, add_zero, EuclideanSpace.inner_single_right] at hle
  simpa using hle

private lemma add_single_inr_mem_domain {dFree dPos m : ℕ}
    {z : PrimalDualSpace dFree dPos m} (hz : ∀ k : Fin dPos, 0 ≤ z.ofLp.1 (Sum.inr k))
    (i : Fin dPos) (r : ℝ) (hr : 0 ≤ z.ofLp.1 (Sum.inr i) + r) :
    z + WithLp.toLp 2 (EuclideanSpace.single (Sum.inr i) r, 0) ∈
      primalDualDomain dFree dPos m := by
  intro k
  by_cases hk : k = i
  · subst hk
    change 0 ≤ z.ofLp.1 (Sum.inr k) + (EuclideanSpace.single (Sum.inr k) r) (Sum.inr k)
    rw [PiLp.single_eq_same 2]
    exact hr
  · change 0 ≤ z.ofLp.1 (Sum.inr k) + (EuclideanSpace.single (Sum.inr i) r) (Sum.inr k)
    rw [PiLp.single_eq_of_ne 2 (by simpa using hk), add_zero]
    exact hz k

/-- Componentwise characterization of the convex normal cone $N_D(z)$ to `primalDualDomain`:
`w ∈ convexNormalCone (primalDualDomain dFree dPos m) z` iff `z ∈ D`, the unconstrained primal
and dual components of `w` vanish, and each nonnegative coordinate satisfies complementarity and
sign conditions. -/
theorem mem_convexNormalCone_primalDualDomain_iff {dFree dPos m : ℕ}
    (z w : PrimalDualSpace dFree dPos m) :
    w ∈ VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m) z ↔
      (∀ i : Fin dPos, 0 ≤ z.ofLp.1 (Sum.inr i)) ∧
      (∀ i : Fin dFree, w.ofLp.1 (Sum.inl i) = 0) ∧
      (∀ i : Fin dPos,
        (0 < z.ofLp.1 (Sum.inr i) → w.ofLp.1 (Sum.inr i) = 0) ∧
        (z.ofLp.1 (Sum.inr i) = 0 → w.ofLp.1 (Sum.inr i) ≤ 0)) ∧
      (∀ j : Fin m, w.ofLp.2 j = 0) := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff, mem_primalDualDomain_iff]
  refine ⟨fun ⟨hz, hnorm⟩ ↦ ⟨hz, fun i ↦ ?_, fun i ↦ ⟨fun hi_pos ↦ ?_, fun hi_zero ↦ ?_⟩,
      fun j ↦ ?_⟩,
    fun ⟨hz, hwFree, hwPos, hwDual⟩ ↦ ⟨hz, fun u hu ↦ ?_⟩⟩
  · have hle := inner_primal_single_le_zero hnorm (Sum.inl i) (w.ofLp.1 (Sum.inl i))
      fun k ↦ by
        change 0 ≤ z.ofLp.1 (Sum.inr k) +
          (EuclideanSpace.single (Sum.inl i) (w.ofLp.1 (Sum.inl i))) (Sum.inr k)
        rw [PiLp.single_eq_of_ne 2 (by simp), add_zero]
        exact hz k
    nlinarith
  · have hle_pos : w.ofLp.1 (Sum.inr i) ≤ 0 := by
      have hle := inner_primal_single_le_zero hnorm (Sum.inr i) (1 : ℝ)
        (add_single_inr_mem_domain hz i 1 (by linarith [hz i]))
      linarith
    have hge_zero : 0 ≤ w.ofLp.1 (Sum.inr i) := by
      let t : ℝ := min 1 (z.ofLp.1 (Sum.inr i))
      have ht_pos : 0 < t := lt_min zero_lt_one hi_pos
      have hle := inner_primal_single_le_zero hnorm (Sum.inr i) (-t)
        (add_single_inr_mem_domain hz i (-t)
          (by linarith [min_le_right 1 (z.ofLp.1 (Sum.inr i))]))
      nlinarith
    exact le_antisymm hle_pos hge_zero
  · have hle := inner_primal_single_le_zero hnorm (Sum.inr i) (1 : ℝ)
      (add_single_inr_mem_domain hz i 1 (by linarith [hi_zero]))
    linarith
  · have hle := hnorm (z + WithLp.toLp 2 (0, EuclideanSpace.single j (w.ofLp.2 j)))
      fun k ↦ by
        change 0 ≤ z.ofLp.1 (Sum.inr k) + (0 : PrimalSpace dFree dPos) (Sum.inr k)
        rw [PiLp.zero_apply, add_zero]
        exact hz k
    rw [add_sub_cancel_left, WithLp.prod_inner_apply] at hle
    change ⟪w.ofLp.1, (0 : PrimalSpace dFree dPos)⟫_ℝ +
      ⟪w.ofLp.2, EuclideanSpace.single j (w.ofLp.2 j)⟫_ℝ ≤ 0 at hle
    rw [inner_zero_right, zero_add, EuclideanSpace.inner_single_right] at hle
    have hsq : w.ofLp.2 j * w.ofLp.2 j ≤ 0 := by simpa using hle
    nlinarith
  · rw [inner_primalDualSpace_eq]
    have hfree : ∑ i : Fin dFree, w.ofLp.1 (Sum.inl i) * (u - z).ofLp.1 (Sum.inl i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hwFree i, zero_mul]
    have hdual : ∑ j : Fin m, w.ofLp.2 j * (u - z).ofLp.2 j = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hwDual j, zero_mul]
    have hpos : ∑ i : Fin dPos, w.ofLp.1 (Sum.inr i) * (u - z).ofLp.1 (Sum.inr i) ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      rcases lt_or_eq_of_le (hz i) with hi_pos | hi_zero
      · rw [(hwPos i).1 hi_pos, zero_mul]
      · have hwi : w.ofLp.1 (Sum.inr i) ≤ 0 := (hwPos i).2 hi_zero.symm
        have hui : 0 ≤ (u - z).ofLp.1 (Sum.inr i) := by
          change 0 ≤ u.ofLp.1 (Sum.inr i) - z.ofLp.1 (Sum.inr i)
          linarith [hu i]
        exact mul_nonpos_of_nonpos_of_nonneg hwi hui
    linarith

end DomainGeometry

/-! ### Saddle Sub-Differential Operator, Variational Inequality, and KKT Optimality -/

section SaddleAndKKT

private lemma inner_transpose_toEuclideanLin {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ)
    (y : EuclideanSpace ℝ p) (x : EuclideanSpace ℝ q) :
    ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ = ⟪y, M.toEuclideanLin x⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial M,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- The homogeneous linear saddle map $(x, y) \mapsto (H x - A^T y, A x)$ on
`PrimalDualSpace dFree dPos m`. -/
noncomputable def saddleLinearMap {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) :
    PrimalDualSpace dFree dPos m →L[ℝ] PrimalDualSpace dFree dPos m :=
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
    (PrimalSpace dFree dPos) (DualSpace m)).toContinuousLinearMap
  let fst := ContinuousLinearMap.fst ℝ (PrimalSpace dFree dPos) (DualSpace m) ∘L e
  let snd := ContinuousLinearMap.snd ℝ (PrimalSpace dFree dPos) (DualSpace m) ∘L e
  (WithLp.prodContinuousLinearEquiv 2 ℝ
      (PrimalSpace dFree dPos) (DualSpace m)).symm.toContinuousLinearMap ∘L
    ((H.toEuclideanLin.toContinuousLinearMap ∘L fst -
      Aᵀ.toEuclideanLin.toContinuousLinearMap ∘L snd).prod
      (A.toEuclideanLin.toContinuousLinearMap ∘L fst))

/-- Definitional unfolding of `saddleLinearMap`. -/
theorem saddleLinearMap_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ) :
    saddleLinearMap H A =
      let e := (WithLp.prodContinuousLinearEquiv 2 ℝ
        (PrimalSpace dFree dPos) (DualSpace m)).toContinuousLinearMap
      let fst := ContinuousLinearMap.fst ℝ (PrimalSpace dFree dPos) (DualSpace m) ∘L e
      let snd := ContinuousLinearMap.snd ℝ (PrimalSpace dFree dPos) (DualSpace m) ∘L e
      (WithLp.prodContinuousLinearEquiv 2 ℝ
          (PrimalSpace dFree dPos) (DualSpace m)).symm.toContinuousLinearMap ∘L
        ((H.toEuclideanLin.toContinuousLinearMap ∘L fst -
          Aᵀ.toEuclideanLin.toContinuousLinearMap ∘L snd).prod
          (A.toEuclideanLin.toContinuousLinearMap ∘L fst)) := by
  rfl

/-- Evaluation formula for `saddleLinearMap`. -/
@[simp, grind =]
theorem saddleLinearMap_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (z : PrimalDualSpace dFree dPos m) :
    saddleLinearMap H A z =
      WithLp.toLp 2
        (H.toEuclideanLin z.ofLp.1 - Aᵀ.toEuclideanLin z.ofLp.2,
         A.toEuclideanLin z.ofLp.1) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [saddleLinearMap_def]

/-- The continuous affine KKT mapping $(x, y) \mapsto (H x + g - A^T y, A x - b)$ on
`PrimalDualSpace dFree dPos m`. -/
noncomputable def saddleAffineMap {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    PrimalDualSpace dFree dPos m →ᴬ[ℝ] PrimalDualSpace dFree dPos m :=
  (saddleLinearMap H A).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ (PrimalDualSpace dFree dPos m) (WithLp.toLp 2 (g, -b))

/-- Definitional unfolding of `saddleAffineMap`. -/
theorem saddleAffineMap_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    saddleAffineMap H g A b =
      (saddleLinearMap H A).toContinuousAffineMap +
        ContinuousAffineMap.const ℝ (PrimalDualSpace dFree dPos m)
          (WithLp.toLp 2 (g, -b)) := by
  rfl

/-- Evaluation formula for `saddleAffineMap`. -/
@[simp, grind =]
theorem saddleAffineMap_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (z : PrimalDualSpace dFree dPos m) :
    saddleAffineMap H g A b z =
      WithLp.toLp 2
        (H.toEuclideanLin z.ofLp.1 + g - Aᵀ.toEuclideanLin z.ofLp.2,
         A.toEuclideanLin z.ofLp.1 - b) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [saddleAffineMap_def, sub_eq_add_neg]
    abel
  · simp [saddleAffineMap_def, sub_eq_add_neg]

/-- The saddle sub-differential operator $T_{\mathcal{L}} = N_D + \Phi_{H,g,A,b}$ associated
with the convex quadratic program. -/
noncomputable def saddleOperator {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    PrimalDualSpace dFree dPos m → Set (PrimalDualSpace dFree dPos m) :=
  MonotoneOperator.opAdd
    (VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m))
    (MonotoneOperator.ofFun (fun z ↦ saddleAffineMap H g A b z))

/-- Definitional unfolding of `saddleOperator`. -/
theorem saddleOperator_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    saddleOperator H g A b =
      MonotoneOperator.opAdd
        (VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m))
        (MonotoneOperator.ofFun (fun z ↦ saddleAffineMap H g A b z)) := by
  rfl

/-- Membership characterization for `saddleOperator`. -/
@[simp, grind =]
theorem mem_saddleOperator_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (z w : PrimalDualSpace dFree dPos m) :
    w ∈ saddleOperator H g A b z ↔
      w - saddleAffineMap H g A b z ∈
        VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m) z := by
  rw [saddleOperator_def, MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ by
      have huw : u = w - saddleAffineMap H g A b z := by rw [← huv, hv]; abel
      rwa [← huw],
    fun h ↦ ⟨w - saddleAffineMap H g A b z, h, saddleAffineMap H g A b z, rfl,
      sub_add_cancel _ _⟩⟩

/-- Variational inequality characterization of `zeroSet (saddleOperator H g A b)`:
$0 \in T_{\mathcal{L}}(z) \iff -\Phi_{H,g,A,b}(z) \in N_D(z)$. -/
theorem mem_zeroSet_saddleOperator_iff_vi {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (z : PrimalDualSpace dFree dPos m) :
    z ∈ MonotoneOperator.zeroSet (saddleOperator H g A b) ↔
      -(saddleAffineMap H g A b z) ∈
        VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m) z := by
  rw [MonotoneOperator.mem_zeroSet_iff, mem_saddleOperator_iff, zero_sub]

/-- Inner-product variational inequality characterization of `zeroSet (saddleOperator H g A b)`:
$0 \in T_{\mathcal{L}}(z) \iff z \in D \land \forall z' \in D,\,
\langle \Phi_{H,g,A,b}(z), z' - z \rangle \ge 0$. -/
theorem mem_zeroSet_saddleOperator_iff_inner {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (z : PrimalDualSpace dFree dPos m) :
    z ∈ MonotoneOperator.zeroSet (saddleOperator H g A b) ↔
      z ∈ primalDualDomain dFree dPos m ∧
      ∀ z' ∈ primalDualDomain dFree dPos m, 0 ≤ ⟪saddleAffineMap H g A b z, z' - z⟫_ℝ := by
  rw [mem_zeroSet_saddleOperator_iff_vi, VariationalAnalysis.mem_convexNormalCone_iff]
  simp only [inner_neg_left, neg_nonpos]

/-- Karush–Kuhn–Tucker optimality conditions `(x, y, s)` for the primal-dual quadratic program:
primal feasibility $A\mathbf{x} = \mathbf{b}$ and $\mathbf{x}_{\mathcal{C}} \ge 0$, dual feasibility
$H\mathbf{x} + \mathbf{g} - A^T\mathbf{y} - [0; \mathbf{s}] = 0$ and $\mathbf{s} \ge 0$, and
complementarity $s_i x_{\mathrm{inr}(i)} = 0$. -/
def IsQPPrimalDualKKT {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (x : PrimalSpace dFree dPos)
    (y : DualSpace m)
    (s : Fin dPos → ℝ) : Prop :=
  A *ᵥ x.ofLp = b.ofLp ∧
  (∀ i : Fin dPos, 0 ≤ x (Sum.inr i)) ∧
  H *ᵥ x.ofLp + g.ofLp - Aᵀ *ᵥ y.ofLp - Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧
  (∀ i : Fin dPos, 0 ≤ s i) ∧
  (∀ i : Fin dPos, s i * x (Sum.inr i) = 0)

/-- Definitional unfolding of `IsQPPrimalDualKKT`. -/
theorem isQPPrimalDualKKT_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (x : PrimalSpace dFree dPos)
    (y : DualSpace m)
    (s : Fin dPos → ℝ) :
    IsQPPrimalDualKKT H g A b x y s ↔
      A *ᵥ x.ofLp = b.ofLp ∧
      (∀ i : Fin dPos, 0 ≤ x (Sum.inr i)) ∧
      H *ᵥ x.ofLp + g.ofLp - Aᵀ *ᵥ y.ofLp - Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧
      (∀ i : Fin dPos, 0 ≤ s i) ∧
      (∀ i : Fin dPos, s i * x (Sum.inr i) = 0) :=
  Iff.rfl

/-- Logical characterization of `IsQPPrimalDualKKT`. -/
@[simp, grind =]
theorem isQPPrimalDualKKT_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (x : PrimalSpace dFree dPos)
    (y : DualSpace m)
    (s : Fin dPos → ℝ) :
    IsQPPrimalDualKKT H g A b x y s ↔
      A *ᵥ x.ofLp = b.ofLp ∧
      (∀ i : Fin dPos, 0 ≤ x (Sum.inr i)) ∧
      H *ᵥ x.ofLp + g.ofLp - Aᵀ *ᵥ y.ofLp - Sum.elim (0 : Fin dFree → ℝ) s = 0 ∧
      (∀ i : Fin dPos, 0 ≤ s i) ∧
      (∀ i : Fin dPos, s i * x (Sum.inr i) = 0) :=
  Iff.rfl

private lemma euclideanLin_sub_eq_zero_iff {p q : Type*}
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ)
    (u : EuclideanSpace ℝ q) (v : EuclideanSpace ℝ p) :
    M.toEuclideanLin u = v ↔ M *ᵥ u.ofLp = v.ofLp := by
  rw [Matrix.toLpLin_apply]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩

private lemma dualStationarity_eq_zero_iff {dFree dPos : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g x w : PrimalSpace dFree dPos)
    (s : Fin dPos → ℝ) :
    H *ᵥ x.ofLp + g.ofLp - w.ofLp - Sum.elim (0 : Fin dFree → ℝ) s = 0 ↔
      H.toEuclideanLin x + g - w = WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s) := by
  rw [← (WithLp.ofLp_injective 2).eq_iff, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_toLp,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, sub_eq_zero]

/-- KKT multiplier recovery: any zero `z = (x, y)` of `saddleOperator H g A b` satisfies
`IsQPPrimalDualKKT H g A b x y s` with `s i = (H *ᵥ x.ofLp + g.ofLp - Aᵀ *ᵥ y.ofLp) (Sum.inr i)`.
-/
theorem isQPPrimalDualKKT_of_mem_zeroSet_saddleOperator {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m}
    {z : PrimalDualSpace dFree dPos m}
    (hz : z ∈ MonotoneOperator.zeroSet (saddleOperator H g A b)) :
    IsQPPrimalDualKKT H g A b z.ofLp.1 z.ofLp.2
      (fun i : Fin dPos ↦
        (H *ᵥ z.ofLp.1.ofLp + g.ofLp - Aᵀ *ᵥ z.ofLp.2.ofLp) (Sum.inr i)) := by
  rw [mem_zeroSet_saddleOperator_iff_vi, mem_convexNormalCone_primalDualDomain_iff] at hz
  obtain ⟨hprimal, hfree, hpos, hdual⟩ := hz
  simp only [WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, saddleAffineMap_apply,
    PiLp.neg_apply, neg_eq_zero, neg_nonpos] at hfree hpos hdual
  let r : PrimalSpace dFree dPos :=
    H.toEuclideanLin z.ofLp.1 + g - Aᵀ.toEuclideanLin z.ofLp.2
  have hr_apply : ∀ k, r k = (H *ᵥ z.ofLp.1.ofLp + g.ofLp - Aᵀ *ᵥ z.ofLp.2.ofLp) k := fun k ↦ by
    simp [r, Matrix.toLpLin_apply]
  refine ⟨?_, hprimal, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← euclideanLin_sub_eq_zero_iff]
    ext j
    exact sub_eq_zero.mp (hdual j)
  · rw [dualStationarity_eq_zero_iff]
    ext k
    rcases k with i | i
    · simpa [r] using hfree i
    · exact hr_apply (Sum.inr i)
  · dsimp only
    rw [← hr_apply (Sum.inr i)]
    rcases lt_or_eq_of_le (hprimal i) with hi_pos | hi_zero
    · exact le_of_eq ((hpos i).1 hi_pos).symm
    · exact (hpos i).2 hi_zero.symm
  · dsimp only
    rw [← hr_apply (Sum.inr i)]
    rcases lt_or_eq_of_le (hprimal i) with hi_pos | hi_zero
    · rw [(hpos i).1 hi_pos, zero_mul]
    · rw [← hi_zero, mul_zero]

/-- Exact equivalence between zeros of the saddle operator $T_{\mathcal{L}}$ and existence of a
KKT multiplier vector `s : Fin dPos → ℝ`. -/
theorem mem_zeroSet_saddleOperator_iff_exists_kkt {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (z : PrimalDualSpace dFree dPos m) :
    z ∈ MonotoneOperator.zeroSet (saddleOperator H g A b) ↔
      ∃ s : Fin dPos → ℝ, IsQPPrimalDualKKT H g A b z.ofLp.1 z.ofLp.2 s := by
  refine ⟨fun hz ↦ ⟨_, isQPPrimalDualKKT_of_mem_zeroSet_saddleOperator hz⟩, ?_⟩
  rintro ⟨s, hp_eq, hp_nn, hd_eq, hs_nn, hcomp⟩
  rw [mem_zeroSet_saddleOperator_iff_vi, mem_convexNormalCone_primalDualDomain_iff]
  have hp_lin : A.toEuclideanLin z.ofLp.1 = b :=
    (euclideanLin_sub_eq_zero_iff A z.ofLp.1 b).mpr hp_eq
  have hd_lin : H.toEuclideanLin z.ofLp.1 + g - Aᵀ.toEuclideanLin z.ofLp.2 =
      WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s) :=
    (dualStationarity_eq_zero_iff H g z.ofLp.1 (Aᵀ.toEuclideanLin z.ofLp.2) s).mp hd_eq
  simp only [WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, saddleAffineMap_apply, hd_lin, hp_lin,
    sub_self, PiLp.neg_apply, neg_eq_zero, neg_nonpos]
  refine ⟨hp_nn, fun _ ↦ rfl, fun i ↦ ⟨fun hi_pos ↦ ?_, fun _ ↦ hs_nn i⟩, fun _ ↦ rfl⟩
  exact (mul_eq_zero.mp (hcomp i)).resolve_right hi_pos.ne'

private lemma qpObjective_sub_eq {dFree dPos : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.IsHermitian) (g x x' : PrimalSpace dFree dPos) :
    qpObjective H g x' = qpObjective H g x +
      ⟪H.toEuclideanLin x + g, x' - x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪x' - x, H.toEuclideanLin (x' - x)⟫_ℝ := by
  have hsym : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hx' : x' = x + (x' - x) := (add_sub_cancel x x').symm
  have hquad : ⟪x', H.toEuclideanLin x'⟫_ℝ =
      ⟪x, H.toEuclideanLin x⟫_ℝ + 2 * ⟪H.toEuclideanLin x, x' - x⟫_ℝ +
        ⟪x' - x, H.toEuclideanLin (x' - x)⟫_ℝ := by
    conv_lhs => rw [hx']
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, ← hsym x (x' - x)]
    have hcomm : ⟪x' - x, H.toEuclideanLin x⟫_ℝ = ⟪H.toEuclideanLin x, x' - x⟫_ℝ :=
      real_inner_comm _ _
    rw [hcomm]
    ring
  have hlin : ⟪g, x'⟫_ℝ = ⟪g, x⟫_ℝ + ⟪g, x' - x⟫_ℝ := by
    conv_lhs => rw [hx']
    rw [inner_add_right]
  simp only [qpObjective_apply, hquad, hlin, inner_add_left]
  ring

private lemma qpObjective_sub_qpDualObjective_eq {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.IsHermitian)
    {g : PrimalSpace dFree dPos} {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m}
    {x x' : PrimalSpace dFree dPos} {y' : DualSpace m} {s' : Fin dPos → ℝ}
    (hp_eq : A *ᵥ x.ofLp = b.ofLp)
    (hd_eq : H *ᵥ x'.ofLp + g.ofLp - Aᵀ *ᵥ y'.ofLp - Sum.elim (0 : Fin dFree → ℝ) s' = 0) :
    qpObjective H g x - qpDualObjective H b x' y' =
      (1 / 2 : ℝ) * ⟪x - x', H.toEuclideanLin (x - x')⟫_ℝ +
        ∑ i : Fin dPos, s' i * x (Sum.inr i) := by
  have hsym : H.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hb : A.toEuclideanLin x = b := (euclideanLin_sub_eq_zero_iff A x b).mpr hp_eq
  have hg : g = Aᵀ.toEuclideanLin y' + WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s') -
      H.toEuclideanLin x' := by
    have h1 := (dualStationarity_eq_zero_iff H g x' (Aᵀ.toEuclideanLin y') s').mp hd_eq
    rw [← sub_eq_zero] at h1 ⊢
    rw [← h1]
    abel
  have hinner_g : ⟪g, x⟫_ℝ - ⟪b, y'⟫_ℝ =
      (∑ i : Fin dPos, s' i * x (Sum.inr i)) - ⟪x', H.toEuclideanLin x⟫_ℝ := by
    rw [hg, ← hb, inner_sub_left, inner_add_left, inner_transpose_toEuclideanLin A y' x,
      real_inner_comm (A.toEuclideanLin x) y']
    have hs_inner : ⟪WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s'), x⟫_ℝ =
        ∑ i : Fin dPos, s' i * x (Sum.inr i) := by
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp [RCLike.inner_apply, mul_comm]
    rw [hsym x' x, hs_inner]
    ring
  have hquad : (1 / 2 : ℝ) * ⟪x, H.toEuclideanLin x⟫_ℝ - ⟪x', H.toEuclideanLin x⟫_ℝ +
      (1 / 2 : ℝ) * ⟪x', H.toEuclideanLin x'⟫_ℝ =
      (1 / 2 : ℝ) * ⟪x - x', H.toEuclideanLin (x - x')⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      ← hsym x x', real_inner_comm x' (H.toEuclideanLin x)]
    ring
  simp only [qpObjective_apply, qpDualObjective_apply]
  linarith

/-- Quadratic programming weak duality: for positive semidefinite $H$, any primal-feasible
$\mathbf{x}$ and dual-feasible $(\mathbf{x}', \mathbf{y}', \mathbf{s}')$ satisfy
$\mathbf{b}^T \mathbf{y}' - \frac{1}{2}{\mathbf{x}'}^T H \mathbf{x}' \le
\frac{1}{2}\mathbf{x}^T H \mathbf{x} + \mathbf{g}^T \mathbf{x}$. -/
theorem qpDualObjective_le_qpObjective {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {x x' : PrimalSpace dFree dPos} {y' : DualSpace m} {s' : Fin dPos → ℝ}
    (hp_eq : A *ᵥ x.ofLp = b.ofLp)
    (hp_nn : ∀ i : Fin dPos, 0 ≤ x (Sum.inr i))
    (hd_eq : H *ᵥ x'.ofLp + g.ofLp - Aᵀ *ᵥ y'.ofLp - Sum.elim (0 : Fin dFree → ℝ) s' = 0)
    (hs_nn : ∀ i : Fin dPos, 0 ≤ s' i) :
    qpDualObjective H b x' y' ≤ qpObjective H g x := by
  have hpos : 0 ≤ ⟪x - x', H.toEuclideanLin (x - x')⟫_ℝ :=
    (Matrix.isPositive_toEuclideanLin_iff.mpr hH).inner_nonneg_right (x - x')
  have hsum : 0 ≤ ∑ i : Fin dPos, s' i * x (Sum.inr i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs_nn i) (hp_nn i)
  linarith [qpObjective_sub_qpDualObjective_eq hH.isHermitian hp_eq hd_eq]

/-- Quadratic programming strong duality at KKT points: if $H \succeq 0$ and
`IsQPPrimalDualKKT H g A b x y s`, then the primal and dual objectives are equal. -/
theorem qpDualObjective_eq_qpObjective_of_isQPPrimalDualKKT {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m}
    {x : PrimalSpace dFree dPos} {y : DualSpace m} {s : Fin dPos → ℝ}
    (hkkt : IsQPPrimalDualKKT H g A b x y s) :
    qpDualObjective H b x y = qpObjective H g x := by
  obtain ⟨hp_eq, _, hd_eq, _, hcomp⟩ := hkkt
  have hdiff := qpObjective_sub_qpDualObjective_eq hH.isHermitian hp_eq hd_eq
  simp only [sub_self, map_zero, inner_zero_right, mul_zero, hcomp, Finset.sum_const_zero,
    add_zero] at hdiff
  linarith

/-- Global primal optimality of KKT points: if $H \succeq 0$ and `IsQPPrimalDualKKT H g A b x y s`,
then $\mathbf{x}$ globally minimizes `qpObjective H g` over the primal feasible set. -/
theorem isMinOn_qpObjective_of_isQPPrimalDualKKT {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m}
    {x : PrimalSpace dFree dPos} {y : DualSpace m} {s : Fin dPos → ℝ}
    (hH : H.PosSemidef)
    (hkkt : IsQPPrimalDualKKT H g A b x y s) :
    IsMinOn (qpObjective H g)
      {x' : PrimalSpace dFree dPos | A *ᵥ x'.ofLp = b.ofLp ∧ ∀ i : Fin dPos, 0 ≤ x' (Sum.inr i)}
      x := by
  intro x' ⟨hp'_eq, hp'_nn⟩
  have hweak := qpDualObjective_le_qpObjective hH g A b hp'_eq hp'_nn hkkt.2.2.1 hkkt.2.2.2.1
  have hstrong := qpDualObjective_eq_qpObjective_of_isQPPrimalDualKKT hH hkkt
  exact hstrong.symm.trans_le hweak

/-- Saddle-point property of KKT points: if $H \succeq 0$ and `IsQPPrimalDualKKT H g A b x y s`,
then $(\mathbf{x}, \mathbf{y})$ is a saddle point of `qpLagrangian H g A b` on
`{x' | ∀ i, 0 ≤ x' (Sum.inr i)} × DualSpace m`. -/
theorem isSaddlePoint_qpLagrangian_of_isQPPrimalDualKKT {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    {g : PrimalSpace dFree dPos}
    {A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ}
    {b : DualSpace m}
    {x : PrimalSpace dFree dPos} {y : DualSpace m} {s : Fin dPos → ℝ}
    (hH : H.PosSemidef)
    (hkkt : IsQPPrimalDualKKT H g A b x y s) :
    (∀ x' : PrimalSpace dFree dPos, (∀ i : Fin dPos, 0 ≤ x' (Sum.inr i)) →
      qpLagrangian H g A b x y ≤ qpLagrangian H g A b x' y) ∧
    (∀ y' : DualSpace m, qpLagrangian H g A b x y' ≤ qpLagrangian H g A b x y) := by
  obtain ⟨hp_eq, _, hd_eq, hs_nn, hcomp⟩ := hkkt
  have hp_lin : A.toEuclideanLin x = b := (euclideanLin_sub_eq_zero_iff A x b).mpr hp_eq
  refine ⟨fun x' hx' ↦ ?_, fun y' ↦ ?_⟩
  · have hquad := qpObjective_sub_eq hH.isHermitian g x x'
    have hpos : 0 ≤ ⟪x' - x, H.toEuclideanLin (x' - x)⟫_ℝ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr hH).inner_nonneg_right (x' - x)
    have hd_lin : H.toEuclideanLin x + g =
        Aᵀ.toEuclideanLin y + WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s) :=
      (sub_eq_iff_eq_add.mp
        ((dualStationarity_eq_zero_iff H g x (Aᵀ.toEuclideanLin y) s).mp hd_eq)).trans
        (add_comm _ _)
    have hinner : ⟪H.toEuclideanLin x + g, x' - x⟫_ℝ =
        ⟪y, A.toEuclideanLin x' - b⟫_ℝ + ∑ i : Fin dPos, s i * x' (Sum.inr i) := by
      rw [hd_lin, inner_add_left, inner_transpose_toEuclideanLin A y (x' - x),
        map_sub, hp_lin]
      have hs_in : ⟪WithLp.toLp 2 (Sum.elim (0 : Fin dFree → ℝ) s), x' - x⟫_ℝ =
          ∑ i : Fin dPos, s i * x' (Sum.inr i) := by
        rw [PiLp.inner_apply, Fintype.sum_sum_type]
        simp only [Sum.elim_inl, Pi.zero_apply, RCLike.inner_apply,
          conj_trivial, mul_zero, Finset.sum_const_zero, Sum.elim_inr, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (x' (Sum.inr i) - x (Sum.inr i)) * s i = s i * x' (Sum.inr i)
        linarith [hcomp i]
      rw [hs_in]
    have hsum_nn : 0 ≤ ∑ i : Fin dPos, s i * x' (Sum.inr i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs_nn i) (hx' i)
    simp only [qpLagrangian_apply, hp_lin, sub_self, inner_zero_right, sub_zero]
    linarith
  · simp only [qpLagrangian_apply, hp_lin, sub_self, inner_zero_right, sub_zero, le_refl]

/-- Equivalence between zeros of $T_{\mathcal{L}}$ and saddle points of `qpLagrangian H g A b` on
`primalDualDomain dFree dPos m` when $H \succeq 0$. -/
theorem mem_zeroSet_saddleOperator_iff_isSaddlePoint {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (z : PrimalDualSpace dFree dPos m) :
    z ∈ MonotoneOperator.zeroSet (saddleOperator H g A b) ↔
      z ∈ primalDualDomain dFree dPos m ∧
      (∀ x' : PrimalSpace dFree dPos, (∀ i : Fin dPos, 0 ≤ x' (Sum.inr i)) →
        qpLagrangian H g A b z.ofLp.1 z.ofLp.2 ≤ qpLagrangian H g A b x' z.ofLp.2) ∧
      (∀ y' : DualSpace m,
        qpLagrangian H g A b z.ofLp.1 y' ≤ qpLagrangian H g A b z.ofLp.1 z.ofLp.2) := by
  refine ⟨fun hz ↦ ?_, fun ⟨hz_dom, hmin_x, hmax_y⟩ ↦ ?_⟩
  · obtain ⟨s, hkkt⟩ := (mem_zeroSet_saddleOperator_iff_exists_kkt H g A b z).mp hz
    exact ⟨hkkt.2.1, isSaddlePoint_qpLagrangian_of_isQPPrimalDualKKT hH hkkt⟩
  · have hAx : A.toEuclideanLin z.ofLp.1 = b := by
      let w : DualSpace m := A.toEuclideanLin z.ofLp.1 - b
      have hnonpos : ⟪w, w⟫_ℝ ≤ 0 := by
        have h := hmax_y (z.ofLp.2 - w)
        rw [qpLagrangian_apply, qpLagrangian_apply, inner_sub_left] at h
        change qpObjective H g z.ofLp.1 - (⟪z.ofLp.2, w⟫_ℝ - ⟪w, w⟫_ℝ) ≤
          qpObjective H g z.ofLp.1 - ⟪z.ofLp.2, w⟫_ℝ at h
        linarith
      exact sub_eq_zero.mp (real_inner_self_nonpos.mp hnonpos)
    rw [mem_zeroSet_saddleOperator_iff_inner]
    refine ⟨hz_dom, fun z' hz' ↦ ?_⟩
    let d : PrimalSpace dFree dPos := z'.ofLp.1 - z.ofLp.1
    let L : ℝ := ⟪H.toEuclideanLin z.ofLp.1 + g - Aᵀ.toEuclideanLin z.ofLp.2, d⟫_ℝ
    have hgrad_le : 0 ≤ L := by
      by_contra hlt
      push Not at hlt
      let Q : ℝ := ⟪d, H.toEuclideanLin d⟫_ℝ
      have hQ : 0 ≤ Q := (Matrix.isPositive_toEuclideanLin_iff.mpr hH).inner_nonneg_right d
      let t : ℝ := min (1 / 2) ((-L) / (Q + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hlt) (by linarith))
      have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
      have ht_le_div : t ≤ (-L) / (Q + 1) := min_le_right _ _
      let xt : PrimalSpace dFree dPos := z.ofLp.1 + t • d
      have hxt : ∀ i : Fin dPos, 0 ≤ xt (Sum.inr i) := fun i ↦ by
        simp only [xt, d, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        have h1 : 0 ≤ 1 - t := by linarith
        have h2 : 0 ≤ z.ofLp.1 (Sum.inr i) := hz_dom i
        have h3 : 0 ≤ z'.ofLp.1 (Sum.inr i) := hz' i
        nlinarith
      have hxt_lag := hmin_x xt hxt
      rw [qpLagrangian_apply, qpLagrangian_apply, hAx, sub_self, inner_zero_right, sub_zero,
        qpObjective_sub_eq hH.isHermitian g z.ofLp.1 xt] at hxt_lag
      have hxt_sub : xt - z.ofLp.1 = t • d := by simp [xt]
      have hlin_eq : ⟪H.toEuclideanLin z.ofLp.1 + g, xt - z.ofLp.1⟫_ℝ -
          ⟪z.ofLp.2, A.toEuclideanLin xt - b⟫_ℝ = t * L := by
        rw [hxt_sub, show A.toEuclideanLin (z.ofLp.1 + t • d) - b = t • A.toEuclideanLin d by
          rw [map_add, map_smul, hAx]; abel]
        rw [inner_smul_right, inner_smul_right,
          ← inner_transpose_toEuclideanLin A z.ofLp.2 d, ← mul_sub, ← inner_sub_left]
      have hquad_eq :
          (1 / 2 : ℝ) * ⟪xt - z.ofLp.1, H.toEuclideanLin (xt - z.ofLp.1)⟫_ℝ =
            t * (t * Q / 2) := by
        rw [hxt_sub, map_smul, real_inner_smul_left, inner_smul_right]
        dsimp [Q]
        ring
      have hprod_nn : 0 ≤ t * (L + t * Q / 2) := by
        have hsub := sub_nonneg.mpr hxt_lag
        convert hsub using 1
        linarith [hlin_eq, hquad_eq]
      have hfac_nn : 0 ≤ L + t * Q / 2 := nonneg_of_mul_nonneg_right hprod_nn ht_pos
      have htQ_le : t * (Q + 1) ≤ -L := (le_div_iff₀ (by linarith)).mp ht_le_div
      have htQ_nn : 0 ≤ t * Q := mul_nonneg ht_pos.le hQ
      linarith
    change 0 ≤ ⟪(saddleAffineMap H g A b z).ofLp.1, z'.ofLp.1 - z.ofLp.1⟫_ℝ +
      ⟪(saddleAffineMap H g A b z).ofLp.2, z'.ofLp.2 - z.ofLp.2⟫_ℝ
    rw [saddleAffineMap_apply]
    simp only [hAx, sub_self, inner_zero_left, add_zero]
    exact hgrad_le

end SaddleAndKKT

/-! ### Maximal Monotonicity, Polyhedrality, and Solution-Set Geometry -/

section MaximalMonotonicity

private lemma saddleOperator_eq_shiftValOp {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    saddleOperator H g A b =
      MonotoneOperator.shiftValOp
        (MonotoneOperator.opAdd
          (VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m))
          (MonotoneOperator.ofFun (saddleLinearMap H A)))
        (WithLp.toLp 2 (g, -b)) := by
  rw [saddleOperator_def, MonotoneOperator.shiftValOp_eq_opAdd, MonotoneOperator.opAdd_assoc,
    MonotoneOperator.opAdd_ofFun]
  congr 2

/-- For positive semidefinite $H$, the saddle sub-differential operator `saddleOperator H g A b`
is maximally monotone on `PrimalDualSpace dFree dPos m`. -/
theorem isMaximalMonotone_saddleOperator {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    MonotoneOperator.IsMaximalMonotone (saddleOperator H g A b) := by
  rw [saddleOperator_eq_shiftValOp]
  have hN : MonotoneOperator.IsMaximalMonotone
      (VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m)) :=
    MonotoneOperator.isMaximalMonotone_convexNormalCone
      (nonempty_primalDualDomain dFree dPos m)
      (isClosed_primalDualDomain dFree dPos m)
      (convex_primalDualDomain dFree dPos m)
  have hS : ∀ z : PrimalDualSpace dFree dPos m, 0 ≤ ⟪z, saddleLinearMap H A z⟫_ℝ := fun z ↦ by
    change 0 ≤ ⟪z.ofLp.1, (saddleLinearMap H A z).ofLp.1⟫_ℝ +
      ⟪z.ofLp.2, (saddleLinearMap H A z).ofLp.2⟫_ℝ
    rw [saddleLinearMap_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, inner_sub_right,
      real_inner_comm (Aᵀ.toEuclideanLin z.ofLp.2) z.ofLp.1,
      inner_transpose_toEuclideanLin A z.ofLp.2 z.ofLp.1]
    have hpos : 0 ≤ ⟪z.ofLp.1, H.toEuclideanLin z.ofLp.1⟫_ℝ :=
      (Matrix.isPositive_toEuclideanLin_iff.mpr hH).inner_nonneg_right z.ofLp.1
    linarith
  exact (hN.add_continuousLinearMap hS).shiftValOp (WithLp.toLp 2 (g, -b))

/-- For positive semidefinite $H$, the solution set `zeroSet (saddleOperator H g A b)` is closed.
-/
theorem isClosed_zeroSet_saddleOperator {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    IsClosed (MonotoneOperator.zeroSet (saddleOperator H g A b)) :=
  (isMaximalMonotone_saddleOperator hH g A b).isClosed_zeroSet

/-- For positive semidefinite $H$, the solution set `zeroSet (saddleOperator H g A b)` is convex.
-/
theorem convex_zeroSet_saddleOperator {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    Convex ℝ (MonotoneOperator.zeroSet (saddleOperator H g A b)) :=
  (isMaximalMonotone_saddleOperator hH g A b).convex_zeroSet

/-- The saddle sub-differential operator `saddleOperator H g A b` is a polyhedral multifunction.
-/
theorem isPolyhedralMultifunction_saddleOperator {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m) :
    MonotoneOperator.IsPolyhedralMultifunction (saddleOperator H g A b) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (PrimalSpace dFree dPos) (DualSpace m)).symm
  have hfin : FiniteDimensional ℝ (PrimalDualSpace dFree dPos m) :=
    e.toLinearEquiv.finiteDimensional
  rw [saddleOperator_def]
  exact (MonotoneOperator.isPolyhedralMultifunction_convexNormalCone
    (isConvexPolyhedron_primalDualDomain dFree dPos m)).add_continuousAffineMap
      (saddleAffineMap H g A b)

end MaximalMonotonicity

/-! ### Preconditioned Proximal Point Operator $\mathcal{P}$ -/

section ProximalOperator

/-- The block-diagonal proximal regularization operator
$\Sigma = \mathrm{blockdiag}(\rho I_d, \delta I_m)$ on `PrimalDualSpace dFree dPos m`. -/
noncomputable def regMetricOp (dFree dPos m : ℕ) (ρ δ : ℝ) :
    PrimalDualSpace dFree dPos m →L[ℝ] PrimalDualSpace dFree dPos m :=
  MonotoneOperator.prodMetricOp
    (ρ • ContinuousLinearMap.id ℝ (PrimalSpace dFree dPos))
    (δ • ContinuousLinearMap.id ℝ (DualSpace m))

/-- Definitional unfolding of `regMetricOp`. -/
theorem regMetricOp_def (dFree dPos m : ℕ) (ρ δ : ℝ) :
    regMetricOp dFree dPos m ρ δ =
      MonotoneOperator.prodMetricOp
        (ρ • ContinuousLinearMap.id ℝ (PrimalSpace dFree dPos))
        (δ • ContinuousLinearMap.id ℝ (DualSpace m)) := by
  rfl

/-- Evaluation formula for `regMetricOp`. -/
@[simp, grind =]
theorem regMetricOp_apply (dFree dPos m : ℕ) (ρ δ : ℝ)
    (z : PrimalDualSpace dFree dPos m) :
    regMetricOp dFree dPos m ρ δ z = WithLp.toLp 2 (ρ • z.ofLp.1, δ • z.ofLp.2) := by
  rfl

private lemma isMetricOperator_smul_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) :
    MonotoneOperator.IsMetricOperator (c • ContinuousLinearMap.id ℝ E) c c :=
  ⟨fun u v ↦ by simp [real_inner_smul_left, real_inner_smul_right], hc,
    fun u ↦ by simp [real_inner_smul_right],
    fun u ↦ by simp [real_inner_smul_right]⟩

/-- For positive regularization parameters $\rho > 0$ and $\delta > 0$,
`regMetricOp dFree dPos m ρ δ` is a metric operator with spectral bounds
$(\min(\rho, \delta), \max(\rho, \delta))$. -/
theorem isMetricOperator_regMetricOp (dFree dPos m : ℕ) {ρ δ : ℝ}
    (hρ : 0 < ρ) (hδ : 0 < δ) :
    MonotoneOperator.IsMetricOperator (regMetricOp dFree dPos m ρ δ) (min ρ δ) (max ρ δ) :=
  (isMetricOperator_smul_id hρ).prod (isMetricOperator_smul_id hδ)

/-- The preconditioned proximal point operator
$\mathcal{P} = (I + \Sigma^{-1} T_{\mathcal{L}})^{-1}$ on `PrimalDualSpace dFree dPos m`. -/
noncomputable def saddleProxOp {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (ρ δ : ℝ) (zk : PrimalDualSpace dFree dPos m) : PrimalDualSpace dFree dPos m :=
  MonotoneOperator.precondResolvent
    (regMetricOp dFree dPos m ρ δ) (saddleOperator H g A b) 1 zk

/-- Definitional unfolding of `saddleProxOp`. -/
theorem saddleProxOp_def {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (ρ δ : ℝ) :
    saddleProxOp H g A b ρ δ =
      MonotoneOperator.precondResolvent
        (regMetricOp dFree dPos m ρ δ) (saddleOperator H g A b) 1 := by
  rfl

/-- Evaluation formula for `saddleProxOp`. -/
@[simp, grind =]
theorem saddleProxOp_apply {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (ρ δ : ℝ) (zk : PrimalDualSpace dFree dPos m) :
    saddleProxOp H g A b ρ δ zk =
      MonotoneOperator.precondResolvent
        (regMetricOp dFree dPos m ρ δ) (saddleOperator H g A b) 1 zk := by
  rfl

private lemma mem_regSaddle_iff {dFree dPos m : ℕ}
    (H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    (ρ δ : ℝ) (zk z : PrimalDualSpace dFree dPos m) :
    (0 : PrimalDualSpace dFree dPos m) ∈
      MonotoneOperator.opAdd (saddleOperator H g A b)
        (MonotoneOperator.ofFun fun w ↦ regMetricOp dFree dPos m ρ δ (w - zk)) z ↔
      (1 / (1 : ℝ)) • regMetricOp dFree dPos m ρ δ (zk - z) ∈ saddleOperator H g A b z := by
  rw [MonotoneOperator.mem_opAdd_iff]
  simp only [MonotoneOperator.mem_ofFun_iff, one_div, inv_one, one_smul]
  have hneg : -(regMetricOp dFree dPos m ρ δ (z - zk)) = regMetricOp dFree dPos m ρ δ (zk - z) := by
    rw [← map_neg, neg_sub]
  constructor
  · rintro ⟨u, hu, _, rfl, hu0⟩
    have hu_eq : u = -(regMetricOp dFree dPos m ρ δ (z - zk)) := eq_neg_of_add_eq_zero_left hu0
    rwa [hu_eq, hneg] at hu
  · intro hz
    refine ⟨regMetricOp dFree dPos m ρ δ (zk - z), hz, regMetricOp dFree dPos m ρ δ (z - zk),
      rfl, ?_⟩
    rw [← hneg, neg_add_cancel]

/-- Unique existence of the regularized saddle subproblem solution defining
$\mathcal{P}(\mathbf{x}_k, \mathbf{y}_k)$. -/
theorem existsUnique_saddleProxOp {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (zk : PrimalDualSpace dFree dPos m) :
    ∃! z : PrimalDualSpace dFree dPos m,
      (0 : PrimalDualSpace dFree dPos m) ∈
        MonotoneOperator.opAdd (saddleOperator H g A b)
          (MonotoneOperator.ofFun fun w ↦ regMetricOp dFree dPos m ρ δ (w - zk)) z := by
  simpa only [mem_regSaddle_iff] using
    (isMaximalMonotone_saddleOperator hH g A b).existsUnique_precondResolvent_mem
      (isMetricOperator_regMetricOp dFree dPos m hρ hδ) zero_lt_one zk

/-- Equivalence between `z = saddleProxOp H g A b ρ δ zk` and the regularized saddle inclusion
$0 \in T_{\mathcal{L}}(z) + \Sigma(z - z_k)$. -/
theorem eq_saddleProxOp_iff_regSaddle {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (z zk : PrimalDualSpace dFree dPos m) :
    z = saddleProxOp H g A b ρ δ zk ↔
      (0 : PrimalDualSpace dFree dPos m) ∈
        MonotoneOperator.opAdd (saddleOperator H g A b)
          (MonotoneOperator.ofFun fun w ↦ regMetricOp dFree dPos m ρ δ (w - zk)) z := by
  rw [saddleProxOp_apply,
    (isMaximalMonotone_saddleOperator hH g A b).eq_precondResolvent_iff
      (isMetricOperator_regMetricOp dFree dPos m hρ hδ) zero_lt_one,
    mem_regSaddle_iff]

/-- Regularized variational inequality characterization of `saddleProxOp`:
$z = \mathcal{P}(z_k) \iff -(\Phi_{H,g,A,b}(z) + \Sigma(z - z_k)) \in N_D(z)$. -/
theorem eq_saddleProxOp_iff_regVI {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (z zk : PrimalDualSpace dFree dPos m) :
    z = saddleProxOp H g A b ρ δ zk ↔
      -(saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk)) ∈
        VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m) z := by
  rw [eq_saddleProxOp_iff_regSaddle hH g A b hρ hδ z zk, mem_regSaddle_iff,
    mem_saddleOperator_iff]
  simp only [one_div, inv_one, one_smul]
  rw [show regMetricOp dFree dPos m ρ δ (zk - z) - saddleAffineMap H g A b z =
    -(saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk)) by
      rw [show zk - z = -(z - zk) by abel, map_neg]; abel]

/-- Explicit block-matrix regularized variational inequality characterization of `saddleProxOp`. -/
theorem eq_saddleProxOp_iff_regVI_matrix {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (z zk : PrimalDualSpace dFree dPos m) :
    z = saddleProxOp H g A b ρ δ zk ↔
      WithLp.toLp 2
        (-((H + ρ • (1 : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
              ).toEuclideanLin z.ofLp.1 - Aᵀ.toEuclideanLin z.ofLp.2) +
            (-g + ρ • zk.ofLp.1),
         -(A.toEuclideanLin z.ofLp.1 +
              (δ • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin z.ofLp.2) +
            (b + δ • zk.ofLp.2)) ∈
        VariationalAnalysis.convexNormalCone (primalDualDomain dFree dPos m) z := by
  rw [eq_saddleProxOp_iff_regVI hH g A b hρ hδ z zk]
  suffices h :
      -(saddleAffineMap H g A b z + regMetricOp dFree dPos m ρ δ (z - zk)) =
        WithLp.toLp 2
          (-((H + ρ • (1 : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ)
                ).toEuclideanLin z.ofLp.1 - Aᵀ.toEuclideanLin z.ofLp.2) +
              (-g + ρ • zk.ofLp.1),
           -(A.toEuclideanLin z.ofLp.1 +
                (δ • (1 : Matrix (Fin m) (Fin m) ℝ)).toEuclideanLin z.ofLp.2) +
              (b + δ • zk.ofLp.2)) by
    rw [h]
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;>
    (simp [map_add, map_smul, Matrix.toLpLin_one, sub_eq_add_neg]; abel)

/-- Fixed points of $\mathcal{P}$ coincide with zeros of $T_{\mathcal{L}}$:
$\mathcal{P}(z) = z \iff z \in T_{\mathcal{L}}^{-1}(0)$. -/
theorem isFixedPt_saddleProxOp_iff {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (z : PrimalDualSpace dFree dPos m) :
    saddleProxOp H g A b ρ δ z = z ↔
      z ∈ MonotoneOperator.zeroSet (saddleOperator H g A b) := by
  rw [saddleProxOp_apply]
  exact (isMaximalMonotone_saddleOperator hH g A b).precondResolvent_eq_self_iff
    (isMetricOperator_regMetricOp dFree dPos m hρ hδ) zero_lt_one

/-- Firm nonexpansiveness of $\mathcal{P}$ in the $\Sigma$-weighted metric norm. -/
theorem firm_nonexpansive_saddleProxOp {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (z₁ z₂ : PrimalDualSpace dFree dPos m) :
    MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
        (saddleProxOp H g A b ρ δ z₁ - saddleProxOp H g A b ρ δ z₂) ^ 2 +
      MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
        ((z₁ - saddleProxOp H g A b ρ δ z₁) - (z₂ - saddleProxOp H g A b ρ δ z₂)) ^ 2 ≤
      MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ) (z₁ - z₂) ^ 2 := by
  simpa only [saddleProxOp_apply] using
    (isMaximalMonotone_saddleOperator hH g A b).precondResolvent_firm_nonexpansive
      (isMetricOperator_regMetricOp dFree dPos m hρ hδ) zero_lt_one z₁ z₂

/-- Nonexpansiveness of $\mathcal{P}$ in the $\Sigma$-weighted metric norm:
$\|\mathcal{P}(z_1) - \mathcal{P}(z_2)\|_\Sigma \le \|z_1 - z_2\|_\Sigma$. -/
theorem metricNorm_saddleProxOp_sub_le {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (z₁ z₂ : PrimalDualSpace dFree dPos m) :
    MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
        (saddleProxOp H g A b ρ δ z₁ - saddleProxOp H g A b ρ δ z₂) ≤
      MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ) (z₁ - z₂) := by
  have hfirm := firm_nonexpansive_saddleProxOp hH g A b hρ hδ z₁ z₂
  nlinarith [sq_nonneg (MonotoneOperator.metricNorm (regMetricOp dFree dPos m ρ δ)
      ((z₁ - saddleProxOp H g A b ρ δ z₁) - (z₂ - saddleProxOp H g A b ρ δ z₂))),
    MonotoneOperator.metricNorm_nonneg (regMetricOp dFree dPos m ρ δ)
      (saddleProxOp H g A b ρ δ z₁ - saddleProxOp H g A b ρ δ z₂),
    MonotoneOperator.metricNorm_nonneg (regMetricOp dFree dPos m ρ δ) (z₁ - z₂)]

/-- Euclidean Lipschitz continuity of $\mathcal{P}$ with constant
$\sqrt{\max(\rho, \delta)} / \sqrt{\min(\rho, \delta)}$. -/
theorem norm_saddleProxOp_sub_le {dFree dPos m : ℕ}
    {H : Matrix (Fin dFree ⊕ Fin dPos) (Fin dFree ⊕ Fin dPos) ℝ}
    (hH : H.PosSemidef)
    (g : PrimalSpace dFree dPos)
    (A : Matrix (Fin m) (Fin dFree ⊕ Fin dPos) ℝ)
    (b : DualSpace m)
    {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (z₁ z₂ : PrimalDualSpace dFree dPos m) :
    ‖saddleProxOp H g A b ρ δ z₁ - saddleProxOp H g A b ρ δ z₂‖ ≤
      (Real.sqrt (max ρ δ) / Real.sqrt (min ρ δ)) * ‖z₁ - z₂‖ := by
  have hM := isMetricOperator_regMetricOp dFree dPos m hρ hδ
  have hmin : 0 < Real.sqrt (min ρ δ) := Real.sqrt_pos.mpr (lt_min hρ hδ)
  have hlow := MonotoneOperator.sqrt_lower_mul_norm_le_metricNorm hM
    (saddleProxOp H g A b ρ δ z₁ - saddleProxOp H g A b ρ δ z₂)
  have hmed := metricNorm_saddleProxOp_sub_le hH g A b hρ hδ z₁ z₂
  have hupp := MonotoneOperator.metricNorm_le_sqrt_upper_mul_norm hM (z₁ - z₂)
  rw [div_mul_eq_mul_div, le_div_iff₀' hmin]
  linarith

/-- Non-degenerate 2D mixed quadratic programming benchmark ($d_{\mathrm{free}} = 1$,
$d_{\mathrm{pos}} = 1$, $m = 1$) verifying joint consistency of positive semidefiniteness,
KKT optimality, topological boundary activity, and fixed-point invariance under `saddleProxOp`. -/
theorem benchmark_mixedQP_kkt_and_proxFixedPt :
    let H : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := 1
    let g : PrimalSpace 1 1 :=
      WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
    let A : Matrix (Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      Matrix.of (fun _ : Fin 1 ↦ Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)))
    let b : DualSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let x : PrimalSpace 1 1 :=
      WithLp.toLp 2 (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)))
    let y : DualSpace 1 := 0
    let s : Fin 1 → ℝ := fun _ ↦ 1
    let z : PrimalDualSpace 1 1 1 := WithLp.toLp 2 (x, y)
    H.PosSemidef ∧
    IsQPPrimalDualKKT H g A b x y s ∧
    z ∈ frontier (primalDualDomain 1 1 1) ∧
    saddleProxOp H g A b 1 1 z = z := by
  intro H g A b x y s z
  have hH : H.PosSemidef :=
    ⟨Matrix.isHermitian_one, fun u ↦ by
      simp [H, Finsupp.sum_fintype]
      nlinarith⟩
  have hkkt : IsQPPrimalDualKKT H g A b x y s := by
    refine ⟨?_, fun _ ↦ le_rfl, ?_, fun _ ↦ zero_le_one, fun _ ↦ mul_zero 1⟩
    · ext j
      fin_cases j
      simp [A, x, b, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    · ext k
      rcases k with i | i <;> fin_cases i <;>
        simp [H, g, A, x, y, s]
  have hfront : z ∈ frontier (primalDualDomain 1 1 1) := by
    rw [mem_frontier_primalDualDomain_iff, mem_frontier_nonnegOrthant_iff]
    exact ⟨fun _ ↦ le_rfl, ⟨0, rfl⟩⟩
  have hfix : saddleProxOp H g A b 1 1 z = z :=
    (isFixedPt_saddleProxOp_iff hH g A b zero_lt_one zero_lt_one z).mpr
      ((mem_zeroSet_saddleOperator_iff_exists_kkt H g A b z).mpr ⟨s, hkkt⟩)
  exact ⟨hH, hkkt, hfront, hfix⟩

end ProximalOperator

end Papers.arxiv_2205_01775

end
