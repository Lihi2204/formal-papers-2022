module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Chakroborty, "Solving Fuzzy Quadratic
   Programming Problems with a Proposed Algorithm", arXiv:2206.07524 (v2),
   https://arxiv.org/abs/2206.07524. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_07524.Defs

/-!
# Numerical Example and Parametric $\alpha$-Cut Analysis

This module formalizes the two-variable triangular fuzzy quadratic programming (FQP) benchmark
originally introduced by Liu (2009) and analyzed in Sections 5 and 6 of Chakroborty
(`arXiv:2206.07524v2`). We construct `liuExampleFQP : FuzzyQP (Fin 2) (Fin 2)`, derive closed-form
parametric formulas for its $\alpha$-cut costs, Hessians, constraint matrices, right-hand sides,
and expanded quadratic objective polynomials, establish spectral definiteness regimes and joint
feasibility of the origin across $\alpha \in [0, 1]$, and verify the exact global optima and
objective values at $\alpha = 0$ and $\alpha = 1$ reported in Table 1.

## Main declarations

- `Papers.arxiv_2206_07524.liuExampleFQP`: Liu's two-variable triangular FQP instance
  (Section 5 example).
- `Papers.arxiv_2206_07524.liuExampleFQP_lowerCost_zero`,
  `Papers.arxiv_2206_07524.liuExampleFQP_lowerCost_one`,
  `Papers.arxiv_2206_07524.liuExampleFQP_upperCost_zero`,
  `Papers.arxiv_2206_07524.liuExampleFQP_upperCost_one`: exact $\alpha$-cut linear cost formulas.
- `Papers.arxiv_2206_07524.liuExampleFQP_lowerQuad_apply`,
  `Papers.arxiv_2206_07524.liuExampleFQP_upperQuad_apply`,
  `Papers.arxiv_2206_07524.liuExampleFQP_lowerMat_apply`,
  `Papers.arxiv_2206_07524.liuExampleFQP_upperMat_apply`,
  `Papers.arxiv_2206_07524.liuExampleFQP_lowerRhs_apply`,
  `Papers.arxiv_2206_07524.liuExampleFQP_upperRhs_apply`: exact matrix and right-hand side
  $\alpha$-cuts (Eq. (8), Eq. (9)).
- `Papers.arxiv_2206_07524.liuExampleFQP_lowerObj_apply`,
  `Papers.arxiv_2206_07524.liuExampleFQP_upperObj_apply`: expanded coordinate polynomials for
  $z_\alpha^L(x)$ and $z_\alpha^U(x)$.
- `Papers.arxiv_2206_07524.liuExampleFQP_upperQuad_posDef`,
  `Papers.arxiv_2206_07524.liuExampleFQP_lowerQuad_posDef`,
  `Papers.arxiv_2206_07524.not_liuExampleFQP_lowerQuad_posSemidef_zero`: positive definiteness of
  $Q_\alpha^U$ on $[0, 1]$ and $Q_\alpha^L$ on $[1/10, 1]$, versus indefiniteness of $Q_0^L$.
- `Papers.arxiv_2206_07524.zero_mem_liuExampleFQP_lowerFeasibleSet`,
  `Papers.arxiv_2206_07524.zero_mem_liuExampleFQP_upperFeasibleSet`: joint non-vacuity of the
  $\alpha$-cut feasible regions across $\alpha \in [0, 1]$.
- `Papers.arxiv_2206_07524.liuExampleFQP_lower_zero_opt`,
  `Papers.arxiv_2206_07524.liuExampleFQP_upper_zero_opt`,
  `Papers.arxiv_2206_07524.liuExampleFQP_upper_zero_eight_opt`,
  `Papers.arxiv_2206_07524.liuExampleFQP_one_opt`: exact global optimality and objective values at
  $\alpha = 0$, $\alpha = 0.8$, and $\alpha = 1$ (Table 1).

## Source correspondence

All anchors refer to `SajalFQP.tex` (`arXiv:2206.07524v2`):

- Section 5 example (`SajalFQP.tex:233–244`): `liuExampleFQP`.
- Section 5, Eq. (8) (`SajalFQP.tex:246–271`): `liuExampleFQP_lowerCost_zero`,
  `liuExampleFQP_lowerCost_one`, `liuExampleFQP_lowerQuad_apply`, `liuExampleFQP_lowerMat_apply`,
  `liuExampleFQP_lowerRhs_apply`, and `liuExampleFQP_lowerObj_apply`.
- Section 5, Eq. (9) (`SajalFQP.tex:273–298`): `liuExampleFQP_upperCost_zero`,
  `liuExampleFQP_upperCost_one`, `liuExampleFQP_upperQuad_apply`, `liuExampleFQP_upperMat_apply`,
  `liuExampleFQP_upperRhs_apply`, and `liuExampleFQP_upperObj_apply`.
- Section 6, Table 1 (`SajalFQP.tex:304–322`): `liuExampleFQP_lower_zero_opt`
  ($z_0^L = -49/12 \approx -4.0833$), `liuExampleFQP_upper_zero_opt` ($z_0^U = -1$),
  `liuExampleFQP_upper_zero_eight_opt` ($z_{0.8}^U = -9/5 = -1.8$), and `liuExampleFQP_one_opt`
  ($z_1^L = z_1^U = -167/80 = -2.0875$).

## Formalization Notes

- In Section 5, Eq. (8) (`SajalFQP.tex:267`), the second constraint right-hand side is
  printed as $2 + 2\alpha$; from $\tilde{b}_2 = (3, 4, 5)$ in the Section 5 example
  (`SajalFQP.tex:241`), the true lower $\alpha$-cut is $b_{2,\alpha}^L = 3 + \alpha$ (proved in
  `liuExampleFQP_lowerRhs_apply`). At $\alpha = 0$, the constraint $x_1 - 2x_2 \le 2$ vs.
  $x_1 - 2x_2 \le 3$ is inactive at the minimizer $(11/12, 1/6)$, so the optimal value $-49/12$
  is unaffected.
- In Section 5, Eq. (9) (`SajalFQP.tex:286, 294`), the $(2, 2)$ constraint matrix entry
  and second right-hand side entry are printed as $0.5 - 0.5\alpha$ and $6 - 2\alpha$; from
  $\tilde{a}_{22} = (-2, -1, -0.5)$ and $\tilde{b}_2 = (3, 4, 5)$, the true upper $\alpha$-cuts are
  $a_{22,\alpha}^U = -1/2 - (1/2)\alpha$ and $b_{2,\alpha}^U = 5 - \alpha$ (proved in
  `liuExampleFQP_upperMat_apply` and `liuExampleFQP_upperRhs_apply`). At $\alpha = 0$, the second
  constraint is inactive at $(1/2, 0)$, so the optimal value $-1$ is unaffected.
- In Section 6, Table 1 (`SajalFQP.tex:310, 312`), the proposed numerical algorithm reports
  $z_1^L = z_1^U = -2.0872$ at $\alpha = 1$, whereas the exact unconstrained minimizer
  $(17/20, 1/20)$ of the strictly convex quadratic objective yields $z_1^L = z_1^U = -167/80 =
  -2.0875$ (as recorded in Mansoori's row of Table 1).
-/

public section

namespace Papers.arxiv_2206_07524

open scoped Matrix

/-! ### Section 5: Liu's Two-Variable Fuzzy Quadratic Program -/

/-- Liu's (2009) two-variable triangular fuzzy quadratic programming problem (Section 5 example,
`SajalFQP.tex:235–243`), with symmetric fuzzy quadratic matrix encoding
`(1/2)[(4, 6, 8) x₁² + (-6, -4, -2) x₁ x₂ + (2, 4, 6) x₂²]`. -/
@[expose] noncomputable def liuExampleFQP : FuzzyQP (Fin 2) (Fin 2) where
  cost :=
    ![⟨-6, -5, -4, by norm_num, by norm_num⟩,
      ⟨1, 3 / 2, 2, by norm_num, by norm_num⟩]
  quad :=
    ![![⟨4, 6, 8, by norm_num, by norm_num⟩,
        ⟨-3, -2, -1, by norm_num, by norm_num⟩],
      ![⟨-3, -2, -1, by norm_num, by norm_num⟩,
        ⟨2, 4, 6, by norm_num, by norm_num⟩]]
  mat :=
    ![![⟨1, 1, 1, by norm_num, by norm_num⟩,
        ⟨1 / 2, 1, 3 / 2, by norm_num, by norm_num⟩],
      ![⟨1, 2, 3, by norm_num, by norm_num⟩,
        ⟨-2, -1, -1 / 2, by norm_num, by norm_num⟩]]
  rhs :=
    ![⟨1, 2, 3, by norm_num, by norm_num⟩,
      ⟨3, 4, 5, by norm_num, by norm_num⟩]

@[simp]
lemma liuExampleFQP_cost_zero :
    liuExampleFQP.cost 0 = ⟨-6, -5, -4, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_cost_one :
    liuExampleFQP.cost 1 = ⟨1, 3 / 2, 2, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_quad_zero_zero :
    liuExampleFQP.quad 0 0 = ⟨4, 6, 8, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_quad_zero_one :
    liuExampleFQP.quad 0 1 = ⟨-3, -2, -1, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_quad_one_zero :
    liuExampleFQP.quad 1 0 = ⟨-3, -2, -1, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_quad_one_one :
    liuExampleFQP.quad 1 1 = ⟨2, 4, 6, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_mat_zero_zero :
    liuExampleFQP.mat 0 0 = ⟨1, 1, 1, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_mat_zero_one :
    liuExampleFQP.mat 0 1 = ⟨1 / 2, 1, 3 / 2, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_mat_one_zero :
    liuExampleFQP.mat 1 0 = ⟨1, 2, 3, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_mat_one_one :
    liuExampleFQP.mat 1 1 = ⟨-2, -1, -1 / 2, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_rhs_zero :
    liuExampleFQP.rhs 0 = ⟨1, 2, 3, by norm_num, by norm_num⟩ := rfl

@[simp]
lemma liuExampleFQP_rhs_one :
    liuExampleFQP.rhs 1 = ⟨3, 4, 5, by norm_num, by norm_num⟩ := rfl

/-- The fuzzy quadratic matrix of `liuExampleFQP` is symmetric. -/
lemma liuExampleFQP_quad_symm (i j : Fin 2) :
    liuExampleFQP.quad i j = liuExampleFQP.quad j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Parametric $\alpha$-Cut Coefficients (Eq. (8) and Eq. (9)) -/

/-- Lower $\alpha$-cut linear cost coefficient $c_{1,\alpha}^L = -6 + \alpha$. -/
lemma liuExampleFQP_lowerCost_zero (α : ℝ) :
    liuExampleFQP.lowerCost α 0 = -6 + α := by
  simp only [FuzzyQP.lowerCost_apply, liuExampleFQP_cost_zero]
  ring

/-- Lower $\alpha$-cut linear cost coefficient $c_{2,\alpha}^L = 1 + \frac{1}{2}\alpha$. -/
lemma liuExampleFQP_lowerCost_one (α : ℝ) :
    liuExampleFQP.lowerCost α 1 = 1 + (1 / 2 : ℝ) * α := by
  simp only [FuzzyQP.lowerCost_apply, liuExampleFQP_cost_one]
  ring

/-- Upper $\alpha$-cut linear cost coefficient $c_{1,\alpha}^U = -4 - \alpha$. -/
lemma liuExampleFQP_upperCost_zero (α : ℝ) :
    liuExampleFQP.upperCost α 0 = -4 - α := by
  simp only [FuzzyQP.upperCost_apply, liuExampleFQP_cost_zero]
  ring

/-- Upper $\alpha$-cut linear cost coefficient $c_{2,\alpha}^U = 2 - \frac{1}{2}\alpha$. -/
lemma liuExampleFQP_upperCost_one (α : ℝ) :
    liuExampleFQP.upperCost α 1 = 2 - (1 / 2 : ℝ) * α := by
  simp only [FuzzyQP.upperCost_apply, liuExampleFQP_cost_one]
  ring

/-- Lower $\alpha$-cut quadratic Hessian $Q_\alpha^L$ (Eq. (8)). -/
lemma liuExampleFQP_lowerQuad_apply (α : ℝ) :
    liuExampleFQP.lowerQuad α = !![4 + 2 * α, -3 + α; -3 + α, 2 + 2 * α] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TriangularFuzzyNum.alphaLower_def] <;> ring

/-- Upper $\alpha$-cut quadratic Hessian $Q_\alpha^U$ (Eq. (9)). -/
lemma liuExampleFQP_upperQuad_apply (α : ℝ) :
    liuExampleFQP.upperQuad α = !![8 - 2 * α, -1 - α; -1 - α, 6 - 2 * α] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TriangularFuzzyNum.alphaUpper_def] <;> ring

/-- Lower $\alpha$-cut constraint matrix $A_\alpha^L$ (Eq. (8)). -/
lemma liuExampleFQP_lowerMat_apply (α : ℝ) :
    liuExampleFQP.lowerMat α = !![1, 1 / 2 + (1 / 2 : ℝ) * α; 1 + α, -2 + α] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TriangularFuzzyNum.alphaLower_def] <;> ring

/-- Upper $\alpha$-cut constraint matrix $A_\alpha^U$ (Eq. (9)). -/
lemma liuExampleFQP_upperMat_apply (α : ℝ) :
    liuExampleFQP.upperMat α = !![1, 3 / 2 - (1 / 2 : ℝ) * α; 3 - α, -1 / 2 - (1 / 2 : ℝ) * α] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TriangularFuzzyNum.alphaUpper_def] <;> ring

/-- Lower $\alpha$-cut right-hand side $b_\alpha^L = (1 + \alpha, 3 + \alpha)^T$. -/
lemma liuExampleFQP_lowerRhs_apply (α : ℝ) :
    liuExampleFQP.lowerRhs α = ![1 + α, 3 + α] := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Upper $\alpha$-cut right-hand side $b_\alpha^U = (3 - \alpha, 5 - \alpha)^T$. -/
lemma liuExampleFQP_upperRhs_apply (α : ℝ) :
    liuExampleFQP.upperRhs α = ![3 - α, 5 - α] := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Verification of the true $\alpha$-cut parameters against the typographical expressions
`2 + 2α`, `1/2 - (1/2)α`, and `6 - 2α` in Eq. (8) and Eq. (9). -/
lemma liuExampleFQP_alphaCut_errata_check (α : ℝ) :
    liuExampleFQP.lowerRhs α 1 = 3 + α ∧
      (α ≠ 1 → liuExampleFQP.lowerRhs α 1 ≠ 2 + 2 * α) ∧
      liuExampleFQP.upperMat α 1 1 = -1 / 2 - (1 / 2 : ℝ) * α ∧
      liuExampleFQP.upperMat α 1 1 ≠ 1 / 2 - (1 / 2 : ℝ) * α ∧
      liuExampleFQP.upperRhs α 1 = 5 - α ∧
      (α ≠ 1 → liuExampleFQP.upperRhs α 1 ≠ 6 - 2 * α) := by
  have h1 : liuExampleFQP.lowerRhs α 1 = 3 + α := by simp; ring
  have h2 : liuExampleFQP.upperMat α 1 1 = -1 / 2 - (1 / 2 : ℝ) * α := by
    simp [TriangularFuzzyNum.alphaUpper_def]; ring
  have h3 : liuExampleFQP.upperRhs α 1 = 5 - α := by simp; ring
  refine ⟨h1, fun hα ↦ ?_, h2, ?_, h3, fun hα ↦ ?_⟩
  · rw [h1]; intro h; apply hα; linarith
  · rw [h2]; intro h; linarith
  · rw [h3]; intro h; apply hα; linarith

/-! ### Expanded Parametric Quadratic Objectives and Feasible Sets -/

/-- Exact expanded coordinate formula for the lower $\alpha$-cut objective $z_\alpha^L(x)$. -/
lemma liuExampleFQP_lowerObj_apply (α : ℝ) (x : Fin 2 → ℝ) :
    liuExampleFQP.lowerObj α x =
      (-6 + α) * x 0 + (1 + (1 / 2 : ℝ) * α) * x 1 +
        (2 + α) * (x 0) ^ 2 + (-3 + α) * (x 0 * x 1) + (1 + α) * (x 1) ^ 2 := by
  rw [FuzzyQP.lowerObj_def, Optimization.qpObj_def, liuExampleFQP_lowerQuad_apply]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Exact expanded coordinate formula for the upper $\alpha$-cut objective $z_\alpha^U(x)$. -/
lemma liuExampleFQP_upperObj_apply (α : ℝ) (x : Fin 2 → ℝ) :
    liuExampleFQP.upperObj α x =
      (-4 - α) * x 0 + (2 - (1 / 2 : ℝ) * α) * x 1 +
        (4 - α) * (x 0) ^ 2 + (-1 - α) * (x 0 * x 1) + (3 - α) * (x 1) ^ 2 := by
  rw [FuzzyQP.upperObj_def, Optimization.qpObj_def, liuExampleFQP_upperQuad_apply]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

/-- Coordinate characterization of membership in `liuExampleFQP.lowerFeasibleSet α`. -/
lemma mem_liuExampleFQP_lowerFeasibleSet_iff (α : ℝ) (x : Fin 2 → ℝ) :
    x ∈ liuExampleFQP.lowerFeasibleSet α ↔
      x 0 + (1 / 2 + (1 / 2 : ℝ) * α) * x 1 ≤ 1 + α ∧
        (1 + α) * x 0 + (-2 + α) * x 1 ≤ 3 + α ∧
        0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [FuzzyQP.mem_lowerFeasibleSet_iff, isNonnegQPFeasible_iff, liuExampleFQP_lowerMat_apply,
    liuExampleFQP_lowerRhs_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two]
  tauto

/-- Coordinate characterization of membership in `liuExampleFQP.upperFeasibleSet α`. -/
lemma mem_liuExampleFQP_upperFeasibleSet_iff (α : ℝ) (x : Fin 2 → ℝ) :
    x ∈ liuExampleFQP.upperFeasibleSet α ↔
      x 0 + (3 / 2 - (1 / 2 : ℝ) * α) * x 1 ≤ 3 - α ∧
        (3 - α) * x 0 + (-1 / 2 - (1 / 2 : ℝ) * α) * x 1 ≤ 5 - α ∧
        0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [FuzzyQP.mem_upperFeasibleSet_iff, isNonnegQPFeasible_iff, liuExampleFQP_upperMat_apply,
    liuExampleFQP_upperRhs_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two]
  tauto

/-! ### Spectral Definiteness Regimes and Joint Feasible-Set Non-Vacuity -/

/-- Determinant of the upper $\alpha$-cut Hessian:
$\det(Q_\alpha^U) = 3\alpha^2 - 30\alpha + 47$. -/
lemma liuExampleFQP_upperQuad_det (α : ℝ) :
    (liuExampleFQP.upperQuad α).det = 3 * α ^ 2 - 30 * α + 47 := by
  rw [liuExampleFQP_upperQuad_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Determinant of the lower $\alpha$-cut Hessian:
$\det(Q_\alpha^L) = 3\alpha^2 + 18\alpha - 1$. -/
lemma liuExampleFQP_lowerQuad_det (α : ℝ) :
    (liuExampleFQP.lowerQuad α).det = 3 * α ^ 2 + 18 * α - 1 := by
  rw [liuExampleFQP_lowerQuad_apply, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- The upper $\alpha$-cut Hessian $Q_\alpha^U$ is positive definite for all $\alpha \in [0, 1]$,
since $8 - 2\alpha \ge 6 > 0$ and $\det(Q_\alpha^U) = 3\alpha^2 - 30\alpha + 47 \ge 20 > 0$. -/
theorem liuExampleFQP_upperQuad_posDef {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (liuExampleFQP.upperQuad α).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    rw [liuExampleFQP_upperQuad_apply]
    fin_cases i <;> fin_cases j <;> simp
  · have h8 : 0 < 8 - 2 * α := by linarith [hα.2]
    have hdet : 0 < 3 * α ^ 2 - 30 * α + 47 := by
      nlinarith [hα.1, hα.2, sq_nonneg (1 - α)]
    have hquad :
        (8 - 2 * α) * (star x ⬝ᵥ (liuExampleFQP.upperQuad α *ᵥ x)) =
          ((8 - 2 * α) * x 0 - (1 + α) * x 1) ^ 2 + (3 * α ^ 2 - 30 * α + 47) * (x 1) ^ 2 := by
      rw [liuExampleFQP_upperQuad_apply]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have hpos :
        0 < ((8 - 2 * α) * x 0 - (1 + α) * x 1) ^ 2 + (3 * α ^ 2 - 30 * α + 47) * (x 1) ^ 2 := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
        have hne : (8 - 2 * α) * x 0 - (1 + α) * x 1 ≠ 0 := by
          rw [hx1, mul_zero, sub_zero]
          exact mul_ne_zero (ne_of_gt h8) hx0
        have hsq : 0 < ((8 - 2 * α) * x 0 - (1 + α) * x 1) ^ 2 := sq_pos_of_ne_zero hne
        nlinarith [sq_nonneg (x 1)]
      · have hsq1 : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
        have hprod : 0 < (3 * α ^ 2 - 30 * α + 47) * (x 1) ^ 2 := mul_pos hdet hsq1
        nlinarith [sq_nonneg ((8 - 2 * α) * x 0 - (1 + α) * x 1)]
    nlinarith

/-- The lower $\alpha$-cut Hessian $Q_\alpha^L$ is positive definite for all $\alpha \in [1/10, 1]$,
since $4 + 2\alpha > 0$ and $\det(Q_\alpha^L) = 3\alpha^2 + 18\alpha - 1 \ge 83/100 > 0$. -/
theorem liuExampleFQP_lowerQuad_posDef {α : ℝ} (hα : α ∈ Set.Icc (1 / 10 : ℝ) 1) :
    (liuExampleFQP.lowerQuad α).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    rw [liuExampleFQP_lowerQuad_apply]
    fin_cases i <;> fin_cases j <;> simp
  · have h4 : 0 < 4 + 2 * α := by linarith [hα.1]
    have hdet : 0 < 3 * α ^ 2 + 18 * α - 1 := by
      nlinarith [hα.1, sq_nonneg (α - 1 / 10)]
    have hquad :
        (4 + 2 * α) * (star x ⬝ᵥ (liuExampleFQP.lowerQuad α *ᵥ x)) =
          ((4 + 2 * α) * x 0 + (-3 + α) * x 1) ^ 2 + (3 * α ^ 2 + 18 * α - 1) * (x 1) ^ 2 := by
      rw [liuExampleFQP_lowerQuad_apply]
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    have hpos :
        0 < ((4 + 2 * α) * x 0 + (-3 + α) * x 1) ^ 2 + (3 * α ^ 2 + 18 * α - 1) * (x 1) ^ 2 := by
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> simp [h0, hx1])
        have hne : (4 + 2 * α) * x 0 + (-3 + α) * x 1 ≠ 0 := by
          rw [hx1, mul_zero, add_zero]
          exact mul_ne_zero (ne_of_gt h4) hx0
        have hsq : 0 < ((4 + 2 * α) * x 0 + (-3 + α) * x 1) ^ 2 := sq_pos_of_ne_zero hne
        nlinarith [sq_nonneg (x 1)]
      · have hsq1 : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero hx1
        have hprod : 0 < (3 * α ^ 2 + 18 * α - 1) * (x 1) ^ 2 := mul_pos hdet hsq1
        nlinarith [sq_nonneg ((4 + 2 * α) * x 0 + (-3 + α) * x 1)]
    nlinarith

/-- At $\alpha = 0$, the lower Hessian $Q_0^L$ has determinant $-1 < 0$ and is not positive
semidefinite, witnessed by $v = (3, 4)^T$ with $v^T Q_0^L v = -4 < 0$. -/
theorem not_liuExampleFQP_lowerQuad_posSemidef_zero :
    ¬ (liuExampleFQP.lowerQuad 0).PosSemidef := by
  intro hpsd
  let v : Fin 2 → ℝ := ![3, 4]
  have hnonneg := hpsd.dotProduct_mulVec_nonneg v
  rw [liuExampleFQP_lowerQuad_apply] at hnonneg
  simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at hnonneg
  linarith

/-- The origin `0 : Fin 2 → ℝ` belongs to `liuExampleFQP.lowerFeasibleSet α` for all
$\alpha \in [0, 1]$, establishing joint non-vacuity of the lower feasible regions. -/
theorem zero_mem_liuExampleFQP_lowerFeasibleSet {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (0 : Fin 2 → ℝ) ∈ liuExampleFQP.lowerFeasibleSet α := by
  rw [mem_liuExampleFQP_lowerFeasibleSet_iff]
  simp only [Pi.zero_apply, mul_zero, add_zero, le_refl, and_true]
  exact ⟨by linarith [hα.1], by linarith [hα.1]⟩

/-- The origin `0 : Fin 2 → ℝ` belongs to `liuExampleFQP.upperFeasibleSet α` for all
$\alpha \in [0, 1]$, establishing joint non-vacuity of the upper feasible regions. -/
theorem zero_mem_liuExampleFQP_upperFeasibleSet {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (0 : Fin 2 → ℝ) ∈ liuExampleFQP.upperFeasibleSet α := by
  rw [mem_liuExampleFQP_upperFeasibleSet_iff]
  simp only [Pi.zero_apply, mul_zero, add_zero, le_refl, and_true]
  exact ⟨by linarith [hα.2], by linarith [hα.2]⟩

/-- The origin `0 : Fin 2 → ℝ` belongs to `liuExampleFQP.alphaFeasibleSet α` for all
$\alpha \in [0, 1]$. -/
theorem zero_mem_liuExampleFQP_alphaFeasibleSet {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (0 : Fin 2 → ℝ) ∈ liuExampleFQP.alphaFeasibleSet α :=
  ⟨zero_mem_liuExampleFQP_lowerFeasibleSet hα, zero_mem_liuExampleFQP_upperFeasibleSet hα⟩

/-! ### Exact Optimal Solutions and Table 1 Values at $\alpha = 0$ and $\alpha = 1$ -/

private lemma liuExampleFQP_lowerObj_zero_decomp (x : Fin 2 → ℝ) :
    liuExampleFQP.lowerObj 0 x =
      -49 / 12 + 3 * (x 1 - 1 / 6) ^ 2 +
        (1 - x 0 - (1 / 2 : ℝ) * x 1) * (2 * (1 - x 0 - (1 / 2 : ℝ) * x 1) + 5 * x 1 + 2) := by
  rw [liuExampleFQP_lowerObj_apply]
  ring

private lemma liuExampleFQP_upperObj_zero_decomp (x : Fin 2 → ℝ) :
    liuExampleFQP.upperObj 0 x =
      -1 + 4 * (x 0 - 1 / 2 - (1 / 8 : ℝ) * x 1) ^ 2 +
        (47 / 16 : ℝ) * (x 1) ^ 2 + (3 / 2 : ℝ) * x 1 := by
  rw [liuExampleFQP_upperObj_apply]
  ring

private lemma liuExampleFQP_lowerObj_one_decomp (x : Fin 2 → ℝ) :
    liuExampleFQP.lowerObj 1 x =
      -167 / 80 + 3 * ((x 0 - 17 / 20) - (1 / 3 : ℝ) * (x 1 - 1 / 20)) ^ 2 +
        (5 / 3 : ℝ) * (x 1 - 1 / 20) ^ 2 := by
  rw [liuExampleFQP_lowerObj_apply]
  ring

/-- Exact global optimality at $\alpha = 0$ for the lower QP (`Table 1`, `SajalFQP.tex:310`):
$x^* = (11/12, 1/6)$ is feasible and achieves $z_0^L(x^*) = -49/12 \approx -4.0833$. -/
theorem liuExampleFQP_lower_zero_opt :
    ![(11 / 12 : ℝ), 1 / 6] ∈ liuExampleFQP.lowerFeasibleSet 0 ∧
      liuExampleFQP.lowerObj 0 ![(11 / 12 : ℝ), 1 / 6] = -49 / 12 ∧
      ∀ x ∈ liuExampleFQP.lowerFeasibleSet 0, (-49 / 12 : ℝ) ≤ liuExampleFQP.lowerObj 0 x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_liuExampleFQP_lowerFeasibleSet_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [liuExampleFQP_lowerObj_zero_decomp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro x hx
    rw [mem_liuExampleFQP_lowerFeasibleSet_iff] at hx
    rcases hx with ⟨hc1, _, _, hx1⟩
    have hs : 0 ≤ 1 - x 0 - (1 / 2 : ℝ) * x 1 := by linarith
    have hlin : 0 ≤ 2 * (1 - x 0 - (1 / 2 : ℝ) * x 1) + 5 * x 1 + 2 := by linarith
    rw [liuExampleFQP_lowerObj_zero_decomp]
    nlinarith [sq_nonneg (x 1 - 1 / 6), mul_nonneg hs hlin]

/-- Uniqueness of the global minimizer `![11 / 12, 1 / 6]` on `liuExampleFQP.lowerFeasibleSet 0`. -/
theorem liuExampleFQP_lower_zero_unique_opt {x : Fin 2 → ℝ}
    (hx : x ∈ liuExampleFQP.lowerFeasibleSet 0)
    (hopt : liuExampleFQP.lowerObj 0 x = -49 / 12) :
    x = ![(11 / 12 : ℝ), 1 / 6] := by
  rw [mem_liuExampleFQP_lowerFeasibleSet_iff] at hx
  rcases hx with ⟨hc1, _, _, hx1⟩
  have hs : 0 ≤ 1 - x 0 - (1 / 2 : ℝ) * x 1 := by linarith
  have hlin : 2 ≤ 2 * (1 - x 0 - (1 / 2 : ℝ) * x 1) + 5 * x 1 + 2 := by linarith
  rw [liuExampleFQP_lowerObj_zero_decomp] at hopt
  have hprod_nonneg : 0 ≤ (1 - x 0 - (1 / 2 : ℝ) * x 1) *
      (2 * (1 - x 0 - (1 / 2 : ℝ) * x 1) + 5 * x 1 + 2) := by nlinarith
  have hsq_zero : (x 1 - 1 / 6) ^ 2 = 0 := by nlinarith [sq_nonneg (x 1 - 1 / 6)]
  have hx1_eq : x 1 = 1 / 6 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
  have hprod_zero : (1 - x 0 - (1 / 2 : ℝ) * x 1) *
      (2 * (1 - x 0 - (1 / 2 : ℝ) * x 1) + 5 * x 1 + 2) = 0 := by linarith
  have hs_zero : 1 - x 0 - (1 / 2 : ℝ) * x 1 = 0 := by
    rcases mul_eq_zero.mp hprod_zero with h0 | h0
    · exact h0
    · linarith
  have hx0_eq : x 0 = 11 / 12 := by linarith
  ext i
  fin_cases i <;> simp [hx0_eq, hx1_eq]

/-- Exact global optimality at $\alpha = 0$ for the upper QP (`Table 1`, `SajalFQP.tex:312`):
$x^* = (1/2, 0)$ is feasible and achieves the minimum value $z_0^U(x^*) = -1$. -/
theorem liuExampleFQP_upper_zero_opt :
    ![(1 / 2 : ℝ), 0] ∈ liuExampleFQP.upperFeasibleSet 0 ∧
      liuExampleFQP.upperObj 0 ![(1 / 2 : ℝ), 0] = -1 ∧
      ∀ x ∈ liuExampleFQP.upperFeasibleSet 0, (-1 : ℝ) ≤ liuExampleFQP.upperObj 0 x := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_liuExampleFQP_upperFeasibleSet_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [liuExampleFQP_upperObj_zero_decomp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · intro x hx
    rw [mem_liuExampleFQP_upperFeasibleSet_iff] at hx
    rcases hx with ⟨_, _, _, hx1⟩
    rw [liuExampleFQP_upperObj_zero_decomp]
    nlinarith [sq_nonneg (x 0 - 1 / 2 - (1 / 8 : ℝ) * x 1), sq_nonneg (x 1)]

/-- Uniqueness of the global minimizer `![1 / 2, 0]` on `liuExampleFQP.upperFeasibleSet 0`. -/
theorem liuExampleFQP_upper_zero_unique_opt {x : Fin 2 → ℝ}
    (hx : x ∈ liuExampleFQP.upperFeasibleSet 0)
    (hopt : liuExampleFQP.upperObj 0 x = -1) :
    x = ![(1 / 2 : ℝ), 0] := by
  rw [mem_liuExampleFQP_upperFeasibleSet_iff] at hx
  rcases hx with ⟨_, _, _, hx1⟩
  rw [liuExampleFQP_upperObj_zero_decomp] at hopt
  have hx1_zero : x 1 = 0 := by
    nlinarith [sq_nonneg (x 0 - 1 / 2 - (1 / 8 : ℝ) * x 1), sq_nonneg (x 1)]
  have hsq_zero : (x 0 - 1 / 2 - (1 / 8 : ℝ) * x 1) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x 0 - 1 / 2 - (1 / 8 : ℝ) * x 1), sq_nonneg (x 1)]
  have hx0_eq : x 0 = 1 / 2 := by
    have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
    linarith
  ext i
  fin_cases i <;> simp [hx0_eq, hx1_zero]

/-- Exact global optimality at $\alpha = 1$ where the lower and upper QPs coincide (`Table 1`,
`SajalFQP.tex:310–320`): $x^* = (17/20, 1/20)$ belongs to `alphaFeasibleSet 1`, achieves
$z_1^L(x^*) = z_1^U(x^*) = -167/80 = -2.0875$, and is the unique global minimizer. -/
theorem liuExampleFQP_one_opt :
    ![(17 / 20 : ℝ), 1 / 20] ∈ liuExampleFQP.alphaFeasibleSet 1 ∧
      liuExampleFQP.lowerObj 1 ![(17 / 20 : ℝ), 1 / 20] = -167 / 80 ∧
      liuExampleFQP.upperObj 1 ![(17 / 20 : ℝ), 1 / 20] = -167 / 80 ∧
      (∀ x ∈ liuExampleFQP.lowerFeasibleSet 1, (-167 / 80 : ℝ) ≤ liuExampleFQP.lowerObj 1 x) ∧
      ∀ x ∈ liuExampleFQP.lowerFeasibleSet 1,
        liuExampleFQP.lowerObj 1 x = -167 / 80 → x = ![(17 / 20 : ℝ), 1 / 20] := by
  have hfeasL : ![(17 / 20 : ℝ), 1 / 20] ∈ liuExampleFQP.lowerFeasibleSet 1 := by
    rw [mem_liuExampleFQP_lowerFeasibleSet_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hfeasU : ![(17 / 20 : ℝ), 1 / 20] ∈ liuExampleFQP.upperFeasibleSet 1 := by
    rw [mem_liuExampleFQP_upperFeasibleSet_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hvalL : liuExampleFQP.lowerObj 1 ![(17 / 20 : ℝ), 1 / 20] = -167 / 80 := by
    rw [liuExampleFQP_lowerObj_one_decomp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hvalU : liuExampleFQP.upperObj 1 ![(17 / 20 : ℝ), 1 / 20] = -167 / 80 := by
    rw [liuExampleFQP_upperObj_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨⟨hfeasL, hfeasU⟩, hvalL, hvalU, ?_, ?_⟩
  · intro x _
    rw [liuExampleFQP_lowerObj_one_decomp]
    nlinarith [sq_nonneg ((x 0 - 17 / 20) - (1 / 3 : ℝ) * (x 1 - 1 / 20)),
      sq_nonneg (x 1 - 1 / 20)]
  · intro x _ hopt
    rw [liuExampleFQP_lowerObj_one_decomp] at hopt
    have hv : (x 1 - 1 / 20) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((x 0 - 17 / 20) - (1 / 3 : ℝ) * (x 1 - 1 / 20)),
        sq_nonneg (x 1 - 1 / 20)]
    have hx1_eq : x 1 = 1 / 20 := sub_eq_zero.mp (sq_eq_zero_iff.mp hv)
    have hu : ((x 0 - 17 / 20) - (1 / 3 : ℝ) * (x 1 - 1 / 20)) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((x 0 - 17 / 20) - (1 / 3 : ℝ) * (x 1 - 1 / 20)),
        sq_nonneg (x 1 - 1 / 20)]
    have hx0_eq : x 0 = 17 / 20 := by
      have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hu)
      linarith
    ext i
    fin_cases i <;> simp [hx0_eq, hx1_eq]

private lemma liuExampleFQP_upperObj_zero_eight_decomp (x : Fin 2 → ℝ) :
    liuExampleFQP.upperObj (4 / 5) x =
      -9 / 5 + (16 / 5 : ℝ) * (x 0 - 3 / 4 - (9 / 32 : ℝ) * x 1) ^ 2 +
        (623 / 320 : ℝ) * (x 1) ^ 2 + (1 / 4 : ℝ) * x 1 := by
  rw [liuExampleFQP_upperObj_apply]
  ring

/-- Exact global optimality at $\alpha = 0.8$ for the upper QP (`Table 1`, `SajalFQP.tex:312`):
$x^* = (3/4, 0)$ is feasible and achieves the exact minimum value $z_{0.8}^U(x^*) = -9/5 = -1.8$. -/
theorem liuExampleFQP_upper_zero_eight_opt :
    ![(3 / 4 : ℝ), 0] ∈ liuExampleFQP.upperFeasibleSet (4 / 5) ∧
      liuExampleFQP.upperObj (4 / 5) ![(3 / 4 : ℝ), 0] = -9 / 5 ∧
      (∀ x ∈ liuExampleFQP.upperFeasibleSet (4 / 5),
        (-9 / 5 : ℝ) ≤ liuExampleFQP.upperObj (4 / 5) x) ∧
      ∀ x ∈ liuExampleFQP.upperFeasibleSet (4 / 5),
        liuExampleFQP.upperObj (4 / 5) x = -9 / 5 → x = ![(3 / 4 : ℝ), 0] := by
  have hfeas : ![(3 / 4 : ℝ), 0] ∈ liuExampleFQP.upperFeasibleSet (4 / 5) := by
    rw [mem_liuExampleFQP_upperFeasibleSet_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hval : liuExampleFQP.upperObj (4 / 5) ![(3 / 4 : ℝ), 0] = -9 / 5 := by
    rw [liuExampleFQP_upperObj_zero_eight_decomp]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine ⟨hfeas, hval, ?_, ?_⟩
  · intro x hx
    rw [mem_liuExampleFQP_upperFeasibleSet_iff] at hx
    rcases hx with ⟨_, _, _, hx1⟩
    rw [liuExampleFQP_upperObj_zero_eight_decomp]
    nlinarith [sq_nonneg (x 0 - 3 / 4 - (9 / 32 : ℝ) * x 1), sq_nonneg (x 1)]
  · intro x hx hopt
    rw [mem_liuExampleFQP_upperFeasibleSet_iff] at hx
    rcases hx with ⟨_, _, _, hx1⟩
    rw [liuExampleFQP_upperObj_zero_eight_decomp] at hopt
    have hx1_zero : x 1 = 0 := by
      nlinarith [sq_nonneg (x 0 - 3 / 4 - (9 / 32 : ℝ) * x 1), sq_nonneg (x 1)]
    have hsq_zero : (x 0 - 3 / 4 - (9 / 32 : ℝ) * x 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - 3 / 4 - (9 / 32 : ℝ) * x 1), sq_nonneg (x 1)]
    have hx0_eq : x 0 = 3 / 4 := by
      have h0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)
      linarith
    ext i
    fin_cases i <;> simp [hx0_eq, hx1_zero]

end Papers.arxiv_2206_07524
