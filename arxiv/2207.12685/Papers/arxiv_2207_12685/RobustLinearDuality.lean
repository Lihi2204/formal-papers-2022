module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bai Cui, Ahmed Zamzam, Andrey Bernstein,
   "Enabling Grid-Aware Market Participation of Aggregate Flexible Resources", arXiv:2207.12685
   (v1), https://arxiv.org/abs/2207.12685. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12685.LinearCostCurve

/-!
# Two-Stage and Single-Stage Robust Linear Programming Duality

This module formalizes the second part of Section III-A ("Linear Generation Cost Curve",
lines 633–658) of Bai Cui, Ahmed Zamzam, and Andrey Bernstein, *"Enabling Grid-Aware Market
Participation of Aggregate Flexible Resources"* (`arXiv:2207.12685v1`), proved under standard Lean
axioms:

1. **Two-stage robust LP and dual single-stage LP reformulation (Equations (23)–(25))**: inner
   primal slack `innerLinearSlack`, dual feasibility `IsLinearDualFeasible` (and its stacked
   block-matrix form `isLinearDualFeasible_iff_fromRows`), dual objective `linearDualObj`,
   single-stage LP feasibility `IsSingleStageLPFeasible`, weak LP duality
   `linearDualObj_le_innerLinearSlack`, general-threshold strong LP duality
   `forall_le_innerLinearSlack_iff_exists_isLinearDualFeasible`, strong LP duality equivalences
   `isRobustLinearFeasible_iff_exists_isSingleStageLPFeasible` and
   `isRobustLinearFeasibleOrthog_iff_exists_isSingleStageLPFeasible` via Farkas' lemma, and optimal
   solution equivalence
   `isRobustLinearFeasibleOrthog_isMin_iff_exists_isSingleStageLPFeasible_isMin`.
2. **Bounded-DER counterexamples to literal printed Equations (24a)/(25b) and omitted
   $\boldsymbol{\mu} \ge \mathbf{0}$**: `IsLiteralPaperLPFeasible`,
   `exists_counterexample_literal_eq_linear_sign_b`, and
   `exists_counterexample_literal_eq_linear_missing_mu_nonneg`, constructed on the bounded DER box
   $0 \le p \le 1$ with strictly positive aggregate box width $\underline{p}^0 < \bar{p}^0$.

## Main declarations

- `Papers.arxiv_2207_12685.innerLinearSlack`, `Papers.arxiv_2207_12685.IsLinearDualFeasible`,
  `Papers.arxiv_2207_12685.isLinearDualFeasible_iff_fromRows`,
  `Papers.arxiv_2207_12685.linearDualObj`, `Papers.arxiv_2207_12685.IsSingleStageLPFeasible`
- `Papers.arxiv_2207_12685.linearDualObj_le_innerLinearSlack`,
  `Papers.arxiv_2207_12685.forall_le_innerLinearSlack_iff_exists_isLinearDualFeasible`,
  `Papers.arxiv_2207_12685.isRobustLinearFeasible_iff_exists_isSingleStageLPFeasible`,
  `Papers.arxiv_2207_12685.isRobustLinearFeasibleOrthog_iff_exists_isSingleStageLPFeasible`
- `Papers.arxiv_2207_12685.IsLiteralPaperLPFeasible`,
  `Papers.arxiv_2207_12685.exists_counterexample_literal_eq_linear_sign_b`,
  `Papers.arxiv_2207_12685.exists_counterexample_literal_eq_linear_missing_mu_nonneg`

## Source correspondence

- Section III-A, lines 633–657, Equations (23)–(25): `innerLinearSlack`, `IsLinearDualFeasible`,
  `linearDualObj`,
  `IsSingleStageLPFeasible`, `linearDualObj_le_innerLinearSlack`,
  `forall_le_innerLinearSlack_iff_exists_isLinearDualFeasible`,
  `isRobustLinearFeasible_iff_exists_isSingleStageLPFeasible`,
  `isRobustLinearFeasibleOrthog_iff_exists_isSingleStageLPFeasible`.

## Formalization Notes

In `arXiv:2207.12685v1`, Section III-A, Equations (24a) and (25b) (lines 644 and 653):
1. With the stationarity constraint $\boldsymbol{\lambda} - \mathbf{y} = 0$ in Equations (24b) and
   (25c) derived from substituting $\mathbf{p}^0 = \mathbf{D}(\mathbf{p}^g - \mathbf{p}^\ell) +
   \mathbf{b}$ into $(\mathbf{p}^0)^\top \mathbf{y} + z$, the constant term in the inner primal
   minimization is $z + \boldsymbol{\lambda}^\top \mathbf{b}$, so the dual objective in Equation
   (24a) and constraint in Equation (25b) require $z + \boldsymbol{\lambda}^\top \mathbf{b} -
   \boldsymbol{\mu}^\top \mathbf{u} \ge 0$ rather than the printed $z - \boldsymbol{\lambda}^\top
   \mathbf{b} - \boldsymbol{\mu}^\top \mathbf{u} \ge 0$
   (`exists_counterexample_literal_eq_linear_sign_b`).
2. The dual multiplier vector $\boldsymbol{\mu}$ associated with $\mathbf{W}(\mathbf{p}^g -
   \mathbf{p}^\ell) \le \mathbf{u}$ requires $\boldsymbol{\mu} \ge \mathbf{0}$, which is omitted in
   Equations (24) and (25) (`exists_counterexample_literal_eq_linear_missing_mu_nonneg`).
-/

public section

namespace Papers.arxiv_2207_12685

open Matrix BigOperators

/-! ### 1. Two-stage and single-stage LP duality reformulation -/

/-- The inner primal slack functional
$(\mathbf{p}^0)^\top \mathbf{y} + z - c_b (\mathbf{p}^g)^\top \mathbf{1} +
c_s (\mathbf{p}^\ell)^\top \mathbf{1}$ minimized over $(\mathbf{p}^0, \mathbf{p}^g, \mathbf{p}^\ell)
\in \mathcal{D}$ in Equation (23b). -/
def innerLinearSlack {T_idx n : Type*} [Fintype T_idx] [Fintype n]
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) : ℝ :=
  w.1 ⬝ᵥ y + z - cb * (w.2.1 ⬝ᵥ onesVec n) + cs * (w.2.2 ⬝ᵥ onesVec n)

lemma innerLinearSlack_def {T_idx n : Type*} [Fintype T_idx] [Fintype n]
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) :
    innerLinearSlack cb cs y z w =
      w.1 ⬝ᵥ y + z - cb * (w.2.1 ⬝ᵥ onesVec n) + cs * (w.2.2 ⬝ᵥ onesVec n) := by rfl

@[simp, grind =]
lemma innerLinearSlack_apply {T_idx n : Type*} [Fintype T_idx] [Fintype n]
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) :
    innerLinearSlack cb cs y z w =
      w.1 ⬝ᵥ y + z - cb * (w.2.1 ⬝ᵥ onesVec n) + cs * (w.2.2 ⬝ᵥ onesVec n) := by rfl

/-- `innerLinearSlack` is the difference between `linearCostCurve` and `customerPayment`. -/
lemma innerLinearSlack_eq_sub {T_idx n : Type*} [Fintype T_idx] [Fintype n]
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) (w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)) :
    innerLinearSlack cb cs y z w =
      linearCostCurve y z w.1 - customerPayment cb cs w.2.1 w.2.2 := by
  simp only [innerLinearSlack_apply, linearCostCurve_apply, customerPayment_def]; ring

/-- Two-stage reformulation equivalence (Equation (23)): `(y, z)` is robustly feasible over
$\mathcal{D}$ if and only if `innerLinearSlack cb cs y z w ≥ 0` on $\mathcal{D}$. -/
theorem isRobustLinearFeasible_iff_forall_innerLinearSlack_nonneg
    {T_idx m n : Type*} [Fintype T_idx] [Fintype n]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ)
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustLinearFeasible D b W u cb cs y z ↔
      ∀ w ∈ polyDisaggSet D b W u, 0 ≤ innerLinearSlack cb cs y z w := by
  rw [isRobustLinearFeasible_iff]
  refine forall₂_congr fun w _ ↦ ?_
  rw [innerLinearSlack_eq_sub, sub_nonneg]

/-- Dual feasibility for the inner minimization problem over $\mathcal{D}$:
$\boldsymbol{\lambda} - \mathbf{y} = 0$, $\boldsymbol{\mu} \ge \mathbf{0}$,
$\mathbf{D}^\top \boldsymbol{\lambda} + \mathbf{W}^\top \boldsymbol{\mu} \ge c_b \mathbf{1}$, and
$-\mathbf{D}^\top \boldsymbol{\lambda} - \mathbf{W}^\top \boldsymbol{\mu} \ge -c_s \mathbf{1}$. -/
def IsLinearDualFeasible {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    (D : Matrix T_idx n ℝ) (W : Matrix m n ℝ) (cb cs : ℝ)
    (y lam : T_idx → ℝ) (mu : m → ℝ) : Prop :=
  lam - y = 0 ∧ 0 ≤ mu ∧
  cb • onesVec n ≤ Dᵀ *ᵥ lam + Wᵀ *ᵥ mu ∧
  (-cs) • onesVec n ≤ -(Dᵀ *ᵥ lam) - Wᵀ *ᵥ mu

lemma isLinearDualFeasible_def {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    (D : Matrix T_idx n ℝ) (W : Matrix m n ℝ) (cb cs : ℝ) (y lam : T_idx → ℝ) (mu : m → ℝ) :
    IsLinearDualFeasible D W cb cs y lam mu =
      (lam - y = 0 ∧ 0 ≤ mu ∧
        cb • onesVec n ≤ Dᵀ *ᵥ lam + Wᵀ *ᵥ mu ∧
        (-cs) • onesVec n ≤ -(Dᵀ *ᵥ lam) - Wᵀ *ᵥ mu) := by rfl

@[simp, grind =]
lemma isLinearDualFeasible_iff {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    {D : Matrix T_idx n ℝ} {W : Matrix m n ℝ} {cb cs : ℝ} {y lam : T_idx → ℝ} {mu : m → ℝ} :
    IsLinearDualFeasible D W cb cs y lam mu ↔
      lam - y = 0 ∧ 0 ≤ mu ∧
        cb • onesVec n ≤ Dᵀ *ᵥ lam + Wᵀ *ᵥ mu ∧
        (-cs) • onesVec n ≤ -(Dᵀ *ᵥ lam) - Wᵀ *ᵥ mu := by rfl

/-- Stacked block-matrix form of `IsLinearDualFeasible` matching Equations (24c) and (25d):
$\begin{bmatrix} \mathbf{D}^\top \\ -\mathbf{D}^\top \end{bmatrix} \boldsymbol{\lambda} +
\begin{bmatrix} \mathbf{W}^\top \\ -\mathbf{W}^\top \end{bmatrix} \boldsymbol{\mu} \ge
\begin{bmatrix} c_b \mathbf{1} \\ -c_s \mathbf{1} \end{bmatrix}$. -/
theorem isLinearDualFeasible_iff_fromRows {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    (D : Matrix T_idx n ℝ) (W : Matrix m n ℝ) (cb cs : ℝ)
    (y lam : T_idx → ℝ) (mu : m → ℝ) :
    IsLinearDualFeasible D W cb cs y lam mu ↔
      lam - y = 0 ∧ 0 ≤ mu ∧
      Sum.elim (cb • onesVec n) ((-cs) • onesVec n) ≤
        Matrix.of (Sum.elim Dᵀ (-Dᵀ)) *ᵥ lam + Matrix.of (Sum.elim Wᵀ (-Wᵀ)) *ᵥ mu := by
  rw [isLinearDualFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hD : ∀ j : n, (Matrix.of (Sum.elim Dᵀ (-Dᵀ)) *ᵥ lam) (Sum.inr j) = -((Dᵀ *ᵥ lam) j) := by
    intro j; change ((-Dᵀ) *ᵥ lam) j = -((Dᵀ *ᵥ lam) j); rw [neg_mulVec, Pi.neg_apply]
  have hW : ∀ j : n, (Matrix.of (Sum.elim Wᵀ (-Wᵀ)) *ᵥ mu) (Sum.inr j) = -((Wᵀ *ᵥ mu) j) := by
    intro j; change ((-Wᵀ) *ᵥ mu) j = -((Wᵀ *ᵥ mu) j); rw [neg_mulVec, Pi.neg_apply]
  have hDl : ∀ j : n, (Matrix.of (Sum.elim Dᵀ (-Dᵀ)) *ᵥ lam) (Sum.inl j) = (Dᵀ *ᵥ lam) j :=
    fun _ ↦ rfl
  have hWl : ∀ j : n, (Matrix.of (Sum.elim Wᵀ (-Wᵀ)) *ᵥ mu) (Sum.inl j) = (Wᵀ *ᵥ mu) j :=
    fun _ ↦ rfl
  simp only [Pi.le_def, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, hDl, hWl, hD, hW]
  rfl

/-- The dual objective value $z + \boldsymbol{\lambda}^\top \mathbf{b} -
\boldsymbol{\mu}^\top \mathbf{u}$ of the inner minimization over $\mathcal{D}$. -/
def linearDualObj {T_idx m : Type*} [Fintype T_idx] [Fintype m]
    (b : T_idx → ℝ) (u : m → ℝ) (z : ℝ) (lam : T_idx → ℝ) (mu : m → ℝ) : ℝ :=
  z + lam ⬝ᵥ b - mu ⬝ᵥ u

lemma linearDualObj_def {T_idx m : Type*} [Fintype T_idx] [Fintype m]
    (b : T_idx → ℝ) (u : m → ℝ) (z : ℝ) (lam : T_idx → ℝ) (mu : m → ℝ) :
    linearDualObj b u z lam mu = z + lam ⬝ᵥ b - mu ⬝ᵥ u := by rfl

@[simp, grind =]
lemma linearDualObj_apply {T_idx m : Type*} [Fintype T_idx] [Fintype m]
    (b : T_idx → ℝ) (u : m → ℝ) (z : ℝ) (lam : T_idx → ℝ) (mu : m → ℝ) :
    linearDualObj b u z lam mu = z + lam ⬝ᵥ b - mu ⬝ᵥ u := by rfl

/-- Feasibility of `(y, z, lam, mu)` for the single-stage linear programming reformulation:
$z + \boldsymbol{\lambda}^\top \mathbf{b} - \boldsymbol{\mu}^\top \mathbf{u} \ge 0$ together with
`IsLinearDualFeasible D W cb cs y lam mu`. -/
def IsSingleStageLPFeasible {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (cb cs : ℝ)
    (y : T_idx → ℝ) (z : ℝ) (lam : T_idx → ℝ) (mu : m → ℝ) : Prop :=
  0 ≤ linearDualObj b u z lam mu ∧ IsLinearDualFeasible D W cb cs y lam mu

lemma isSingleStageLPFeasible_def {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (cb cs : ℝ)
    (y : T_idx → ℝ) (z : ℝ) (lam : T_idx → ℝ) (mu : m → ℝ) :
    IsSingleStageLPFeasible D b W u cb cs y z lam mu =
      (0 ≤ linearDualObj b u z lam mu ∧ IsLinearDualFeasible D W cb cs y lam mu) := by rfl

@[simp, grind =]
lemma isSingleStageLPFeasible_iff {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ} {cb cs : ℝ}
    {y : T_idx → ℝ} {z : ℝ} {lam : T_idx → ℝ} {mu : m → ℝ} :
    IsSingleStageLPFeasible D b W u cb cs y z lam mu ↔
      0 ≤ linearDualObj b u z lam mu ∧ IsLinearDualFeasible D W cb cs y lam mu := by rfl

private lemma dotProduct_le_dotProduct_of_nonneg_right {ι : Type*} [Fintype ι]
    {u v p : ι → ℝ} (huv : u ≤ v) (hp : 0 ≤ p) : u ⬝ᵥ p ≤ v ⬝ᵥ p :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (huv i) (hp i)

private lemma dotProduct_le_dotProduct_of_nonneg_left {ι : Type*} [Fintype ι]
    {m u v : ι → ℝ} (hm : 0 ≤ m) (huv : u ≤ v) : m ⬝ᵥ u ≤ m ⬝ᵥ v :=
  Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (huv i) (hm i)

/-- Weak LP duality between the inner primal minimization over $\mathcal{D}$ and its dual:
for any `w ∈ polyDisaggSet D b W u` and dual feasible `(lam, mu)`,
`linearDualObj b u z lam mu ≤ innerLinearSlack cb cs y z w`. -/
theorem linearDualObj_le_innerLinearSlack {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    [Fintype n] {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ} {lam : T_idx → ℝ} {mu : m → ℝ}
    {w : (T_idx → ℝ) × (n → ℝ) × (n → ℝ)} (hw : w ∈ polyDisaggSet D b W u)
    (hdual : IsLinearDualFeasible D W cb cs y lam mu) :
    linearDualObj b u z lam mu ≤ innerLinearSlack cb cs y z w := by
  obtain ⟨hp0, hW, hpG, hpL⟩ := mem_polyDisaggSet_iff.mp hw
  obtain ⟨hlam_eq, hmu, hdualG, hdualL⟩ := isLinearDualFeasible_iff.mp hdual
  have hlam : lam = y := sub_eq_zero.mp hlam_eq
  have hG_le := dotProduct_le_dotProduct_of_nonneg_right hdualG hpG
  have hL_le := dotProduct_le_dotProduct_of_nonneg_right hdualL hpL
  have hmu_le := dotProduct_le_dotProduct_of_nonneg_left hmu hW
  have hG_lhs : (cb • onesVec n) ⬝ᵥ w.2.1 = cb * (w.2.1 ⬝ᵥ onesVec n) := by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hL_lhs : ((-cs) • onesVec n) ⬝ᵥ w.2.2 = -cs * (w.2.2 ⬝ᵥ onesVec n) := by
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have hcomb :
      (Dᵀ *ᵥ lam + Wᵀ *ᵥ mu) ⬝ᵥ w.2.1 + (-(Dᵀ *ᵥ lam) - Wᵀ *ᵥ mu) ⬝ᵥ w.2.2 =
        (D *ᵥ (w.2.1 - w.2.2)) ⬝ᵥ lam + mu ⬝ᵥ (W *ᵥ (w.2.1 - w.2.2)) := by
    have hD1 : (Dᵀ *ᵥ lam) ⬝ᵥ w.2.1 = (D *ᵥ w.2.1) ⬝ᵥ lam := by
      rw [← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec, dotProduct_comm]
    have hD2 : (Dᵀ *ᵥ lam) ⬝ᵥ w.2.2 = (D *ᵥ w.2.2) ⬝ᵥ lam := by
      rw [← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec, dotProduct_comm]
    have hW1 : (Wᵀ *ᵥ mu) ⬝ᵥ w.2.1 = mu ⬝ᵥ (W *ᵥ w.2.1) := by
      rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
    have hW2 : (Wᵀ *ᵥ mu) ⬝ᵥ w.2.2 = mu ⬝ᵥ (W *ᵥ w.2.2) := by
      rw [← vecMul_transpose, transpose_transpose, dotProduct_mulVec]
    simp only [add_dotProduct, sub_dotProduct, neg_dotProduct, hD1, hD2, hW1, hW2,
      mulVec_sub, dotProduct_sub]; ring
  have hp0_dot : w.1 ⬝ᵥ y = (D *ᵥ (w.2.1 - w.2.2)) ⬝ᵥ lam + lam ⬝ᵥ b := by
    rw [hp0, ← hlam, add_dotProduct, dotProduct_comm b lam]
  simp only [linearDualObj_apply, innerLinearSlack_apply]; linarith

/-- Any `(y, z)` admitting dual variables `(lam, mu)` that satisfy `IsSingleStageLPFeasible` is
robustly feasible over $\mathcal{D}$. -/
theorem isRobustLinearFeasible_of_isSingleStageLPFeasible
    {T_idx m n : Type*} [Fintype T_idx] [Fintype m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} {y : T_idx → ℝ} {z : ℝ} {lam : T_idx → ℝ} {mu : m → ℝ}
    (h : IsSingleStageLPFeasible D b W u cb cs y z lam mu) :
    IsRobustLinearFeasible D b W u cb cs y z := by
  rw [isRobustLinearFeasible_iff_forall_innerLinearSlack_nonneg]
  exact fun w hw ↦ le_trans h.1 (linearDualObj_le_innerLinearSlack hw h.2)

private def disaggPolyMatrix {m n : Type*} [DecidableEq n] (W : Matrix m n ℝ) :
    Matrix (m ⊕ (n ⊕ n)) (n ⊕ n) ℝ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl j => W i j
    | Sum.inl i, Sum.inr j => -W i j
    | Sum.inr (Sum.inl i), Sum.inl j => if i = j then -1 else 0
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr _), Sum.inl _ => 0
    | Sum.inr (Sum.inr i), Sum.inr j => if i = j then -1 else 0

private def disaggPolyRHS {m n : Type*} (u : m → ℝ) : m ⊕ (n ⊕ n) → ℝ :=
  Sum.elim u (Sum.elim 0 0)

private lemma disaggPolyMatrix_mulVec_inl {m n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (s : n ⊕ n → ℝ) (i : m) :
    (disaggPolyMatrix W *ᵥ s) (Sum.inl i) = (W *ᵥ (s ∘ Sum.inl - s ∘ Sum.inr)) i := by
  simp only [mulVec, dotProduct, disaggPolyMatrix, of_apply, Fintype.sum_sum_type, Pi.sub_apply,
    Function.comp_apply, mul_sub, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  ring

private lemma disaggPolyMatrix_mulVec_inr_inl {m n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (s : n ⊕ n → ℝ) (j : n) :
    (disaggPolyMatrix W *ᵥ s) (Sum.inr (Sum.inl j)) = -s (Sum.inl j) := by
  simp [mulVec, dotProduct, disaggPolyMatrix, Fintype.sum_sum_type]

private lemma disaggPolyMatrix_mulVec_inr_inr {m n : Type*} [Fintype n] [DecidableEq n]
    (W : Matrix m n ℝ) (s : n ⊕ n → ℝ) (j : n) :
    (disaggPolyMatrix W *ᵥ s) (Sum.inr (Sum.inr j)) = -s (Sum.inr j) := by
  simp [mulVec, dotProduct, disaggPolyMatrix, Fintype.sum_sum_type]

private lemma disaggPolyMatrix_transpose_mulVec_inl {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (W : Matrix m n ℝ) (ν : m ⊕ (n ⊕ n) → ℝ) (j : n) :
    ((disaggPolyMatrix W)ᵀ *ᵥ ν) (Sum.inl j) =
      (Wᵀ *ᵥ (ν ∘ Sum.inl)) j - ν (Sum.inr (Sum.inl j)) := by
  simp only [mulVec, dotProduct, transpose_apply, disaggPolyMatrix, of_apply,
    Fintype.sum_sum_type, Function.comp_apply, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_const_zero, add_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

private lemma disaggPolyMatrix_transpose_mulVec_inr {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (W : Matrix m n ℝ) (ν : m ⊕ (n ⊕ n) → ℝ) (j : n) :
    ((disaggPolyMatrix W)ᵀ *ᵥ ν) (Sum.inr j) =
      -(Wᵀ *ᵥ (ν ∘ Sum.inl)) j - ν (Sum.inr (Sum.inr j)) := by
  simp only [mulVec, dotProduct, transpose_apply, disaggPolyMatrix, of_apply,
    Fintype.sum_sum_type, Function.comp_apply, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_const_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_neg_distrib]
  ring

private lemma mem_matrixPolyhedron_disaggPolyMatrix_iff {m n : Type*} [Fintype n]
    [DecidableEq n] (W : Matrix m n ℝ) (u : m → ℝ) (s : n ⊕ n → ℝ) :
    s ∈ Matrix.matrixPolyhedron (disaggPolyMatrix W) (disaggPolyRHS u) ↔
      W *ᵥ (s ∘ Sum.inl - s ∘ Sum.inr) ≤ u ∧ 0 ≤ s ∘ Sum.inl ∧ 0 ≤ s ∘ Sum.inr := by
  rw [Matrix.mem_matrixPolyhedron_iff]
  simp [Pi.le_def, Sum.forall, disaggPolyRHS, disaggPolyMatrix_mulVec_inl,
    disaggPolyMatrix_mulVec_inr_inl, disaggPolyMatrix_mulVec_inr_inr]

/-- **General-threshold strong LP duality for the inner minimization problem** (Equations (23b)
and (24)): assuming $\mathcal{D}$ is nonempty, for any threshold $\alpha \in \mathbb{R}$,
`innerLinearSlack cb cs y z w ≥ α` for all $w \in \mathcal{D}$ if and only if there exist dual
variables $(\boldsymbol{\lambda}, \boldsymbol{\mu})$ satisfying `IsLinearDualFeasible` with
`α ≤ linearDualObj b u z lam mu`. -/
theorem forall_le_innerLinearSlack_iff_exists_isLinearDualFeasible
    {T_idx m n : Type*} [Fintype T_idx] [Fintype m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hne : (polyDisaggSet D b W u).Nonempty)
    (cb cs : ℝ) (y : T_idx → ℝ) (z α : ℝ) :
    (∀ w ∈ polyDisaggSet D b W u, α ≤ innerLinearSlack cb cs y z w) ↔
      ∃ lam mu, α ≤ linearDualObj b u z lam mu ∧ IsLinearDualFeasible D W cb cs y lam mu := by
  classical
  constructor
  · intro hbound
    let G := disaggPolyMatrix W
    let g : m ⊕ (n ⊕ n) → ℝ := disaggPolyRHS u
    have hneG : (Matrix.matrixPolyhedron G g).Nonempty := by
      rcases hne with ⟨w, hw⟩
      obtain ⟨_, hW, hpG, hpL⟩ := mem_polyDisaggSet_iff.mp hw
      exact ⟨Sum.elim w.2.1 w.2.2,
        (mem_matrixPolyhedron_disaggPolyMatrix_iff W u _).mpr ⟨hW, hpG, hpL⟩⟩
    let a : n ⊕ n → ℝ :=
      Sum.elim (cb • onesVec n - Dᵀ *ᵥ y) ((-cs) • onesVec n + Dᵀ *ᵥ y)
    let β : ℝ := z + y ⬝ᵥ b - α
    have hprimal : ∀ s ∈ Matrix.matrixPolyhedron G g, a ⬝ᵥ s ≤ β := by
      intro s hs
      rw [mem_matrixPolyhedron_disaggPolyMatrix_iff] at hs
      rcases hs with ⟨hW, hpG, hpL⟩
      let pG : n → ℝ := s ∘ Sum.inl
      let pL : n → ℝ := s ∘ Sum.inr
      have hmem : (D *ᵥ (pG - pL) + b, pG, pL) ∈ polyDisaggSet D b W u :=
        mem_polyDisaggSet_iff.mpr ⟨rfl, hW, hpG, hpL⟩
      have hle := hbound (D *ᵥ (pG - pL) + b, pG, pL) hmem
      have hs_eq : s = Sum.elim pG pL := by ext x; cases x <;> rfl
      have hdot : a ⬝ᵥ s = customerPayment cb cs pG pL - (D *ᵥ (pG - pL)) ⬝ᵥ y := by
        rw [hs_eq]
        have hD1 : (Dᵀ *ᵥ y) ⬝ᵥ pG = (D *ᵥ pG) ⬝ᵥ y := by
          rw [← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec, dotProduct_comm]
        have hD2 : (Dᵀ *ᵥ y) ⬝ᵥ pL = (D *ᵥ pL) ⬝ᵥ y := by
          rw [← vecMul_transpose, transpose_transpose, ← dotProduct_mulVec, dotProduct_comm]
        have hcb : (cb • onesVec n) ⬝ᵥ pG = cb * (pG ⬝ᵥ onesVec n) := by
          rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
        have hcs : ((-cs) • onesVec n) ⬝ᵥ pL = -cs * (pL ⬝ᵥ onesVec n) := by
          rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
        simp only [a, sumElim_dotProduct_sumElim, sub_dotProduct, add_dotProduct,
          hD1, hD2, hcb, hcs, customerPayment_def, mulVec_sub]; ring
      have hslack :
          innerLinearSlack cb cs y z (D *ᵥ (pG - pL) + b, pG, pL) =
            (D *ᵥ (pG - pL)) ⬝ᵥ y + y ⬝ᵥ b + z - customerPayment cb cs pG pL := by
        simp only [innerLinearSlack_eq_sub, linearCostCurve_apply, add_dotProduct,
          dotProduct_comm b y]
      linarith
    obtain ⟨ν, hν_nonneg, hGν, hνg⟩ :=
      (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff hneG a β).mp hprimal
    let mu : m → ℝ := ν ∘ Sum.inl
    let ηG : n → ℝ := ν ∘ Sum.inr ∘ Sum.inl
    let ηL : n → ℝ := ν ∘ Sum.inr ∘ Sum.inr
    have hν_eq : ν = Sum.elim mu (Sum.elim ηG ηL) := by
      ext x; rcases x with i | (j | j) <;> rfl
    refine ⟨y, mu, ?_, isLinearDualFeasible_iff.mpr
      ⟨by simp, fun i ↦ hν_nonneg (Sum.inl i), ?_, ?_⟩⟩
    · have hdot_g : ν ⬝ᵥ g = mu ⬝ᵥ u := by rw [hν_eq]; simp [g, disaggPolyRHS]
      rw [hdot_g] at hνg; simp only [linearDualObj_apply]; linarith
    · intro j
      have hj := congrFun hGν (Sum.inl j)
      have hηG : 0 ≤ ν (Sum.inr (Sum.inl j)) := hν_nonneg (Sum.inr (Sum.inl j))
      have hcol : ((disaggPolyMatrix W)ᵀ *ᵥ ν) (Sum.inl j) =
          (Wᵀ *ᵥ mu) j - ν (Sum.inr (Sum.inl j)) :=
        disaggPolyMatrix_transpose_mulVec_inl W ν j
      simp only [G, a, Sum.elim_inl, Pi.sub_apply] at hj
      change (cb • onesVec n) j ≤ (Dᵀ *ᵥ y) j + (Wᵀ *ᵥ mu) j
      linarith
    · intro j
      have hj := congrFun hGν (Sum.inr j)
      have hηL : 0 ≤ ν (Sum.inr (Sum.inr j)) := hν_nonneg (Sum.inr (Sum.inr j))
      have hcol : ((disaggPolyMatrix W)ᵀ *ᵥ ν) (Sum.inr j) =
          -(Wᵀ *ᵥ mu) j - ν (Sum.inr (Sum.inr j)) :=
        disaggPolyMatrix_transpose_mulVec_inr W ν j
      simp only [G, a, Sum.elim_inr, Pi.add_apply] at hj
      change ((-cs) • onesVec n) j ≤ -(Dᵀ *ᵥ y) j - (Wᵀ *ᵥ mu) j
      linarith
  · rintro ⟨lam, mu, hα, hdual⟩ w hw
    exact hα.trans (linearDualObj_le_innerLinearSlack hw hdual)

/-- **Strong LP duality reformulation over $\mathcal{D}$** (Equations (23)–(25)): assuming
$\mathcal{D}$ is nonempty, `(y, z)` is robustly feasible over $\mathcal{D}$ if and only if there
exist dual variables `(lam, mu)` such that `(y, z, lam, mu)` satisfies `IsSingleStageLPFeasible`. -/
theorem isRobustLinearFeasible_iff_exists_isSingleStageLPFeasible
    {T_idx m n : Type*} [Fintype T_idx] [Fintype m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    (hne : (polyDisaggSet D b W u).Nonempty)
    (cb cs : ℝ) (y : T_idx → ℝ) (z : ℝ) :
    IsRobustLinearFeasible D b W u cb cs y z ↔
      ∃ lam mu, IsSingleStageLPFeasible D b W u cb cs y z lam mu := by
  rw [isRobustLinearFeasible_iff_forall_innerLinearSlack_nonneg,
    forall_le_innerLinearSlack_iff_exists_isLinearDualFeasible hne cb cs y z 0]
  simp only [isSingleStageLPFeasible_iff]

/-- **Strong LP duality reformulation over $\mathcal{D}^+$**: under $c_b < c_s$ and nonemptiness of
$\mathcal{D}^+$, `(y, z)` is robustly feasible over $\mathcal{D}^+$ if and only if there exist dual
variables `(lam, mu)` such that `(y, z, lam, mu)` satisfies `IsSingleStageLPFeasible`. -/
theorem isRobustLinearFeasibleOrthog_iff_exists_isSingleStageLPFeasible
    {T_idx m n : Type*} [Fintype T_idx] [Fintype m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} (hcbcs : cb < cs) (hne : (orthogDisaggSet D b W u).Nonempty)
    (y : T_idx → ℝ) (z : ℝ) :
    IsRobustLinearFeasibleOrthog D b W u cb cs y z ↔
      ∃ lam mu, IsSingleStageLPFeasible D b W u cb cs y z lam mu := by
  have hne_poly : (polyDisaggSet D b W u).Nonempty :=
    (orthogDisaggSet_nonempty_iff_polyDisaggSet_nonempty D b W u).mp hne
  rw [isRobustLinearFeasibleOrthog_iff_isRobustLinearFeasible hcbcs,
    isRobustLinearFeasible_iff_exists_isSingleStageLPFeasible hne_poly]

/-- Optimal-solution equivalence between Equation (17) over $\mathcal{D}^+$ and the single-stage
linear program Equation (25). -/
theorem isRobustLinearFeasibleOrthog_isMin_iff_exists_isSingleStageLPFeasible_isMin
    {T_idx m n : Type*} [Fintype T_idx] [Fintype m] [Fintype n]
    {D : Matrix T_idx n ℝ} {b : T_idx → ℝ} {W : Matrix m n ℝ} {u : m → ℝ}
    {cb cs : ℝ} (hcbcs : cb < cs) (hne : (orthogDisaggSet D b W u).Nonempty)
    (pLow pHigh : T_idx → ℝ) (y_star : T_idx → ℝ) (z_star : ℝ) :
    (IsRobustLinearFeasibleOrthog D b W u cb cs y_star z_star ∧
      ∀ y z, IsRobustLinearFeasibleOrthog D b W u cb cs y z →
        linearObj pLow pHigh y_star z_star ≤ linearObj pLow pHigh y z) ↔
    ((∃ lam_star mu_star, IsSingleStageLPFeasible D b W u cb cs y_star z_star lam_star mu_star) ∧
      ∀ y z lam mu, IsSingleStageLPFeasible D b W u cb cs y z lam mu →
        linearObj pLow pHigh y_star z_star ≤ linearObj pLow pHigh y z) := by
  rw [isRobustLinearFeasibleOrthog_iff_exists_isSingleStageLPFeasible hcbcs hne y_star z_star]
  refine and_congr_right fun _ ↦ ⟨fun hmin y z lam mu hlp ↦ hmin y z
    ((isRobustLinearFeasibleOrthog_iff_exists_isSingleStageLPFeasible hcbcs hne y z).mpr
      ⟨lam, mu, hlp⟩), fun hmin y z horth ↦ ?_⟩
  rcases (isRobustLinearFeasibleOrthog_iff_exists_isSingleStageLPFeasible hcbcs hne y z).mp horth
    with ⟨lam, mu, hlp⟩
  exact hmin y z lam mu hlp

/-! ### 2. Bounded-box counterexamples to literal printed Equations (24a)/(25b) -/

/-- The literal printed constraints of Equation (25) in `arXiv:2207.12685v1`
(printing $z - \boldsymbol{\lambda}^\top \mathbf{b} - \boldsymbol{\mu}^\top \mathbf{u} \ge 0$
instead of $z + \boldsymbol{\lambda}^\top \mathbf{b} - \boldsymbol{\mu}^\top \mathbf{u} \ge 0$
and omitting $\boldsymbol{\mu} \ge \mathbf{0}$). -/
def IsLiteralPaperLPFeasible {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (cb cs : ℝ)
    (y : T_idx → ℝ) (z : ℝ) (lam : T_idx → ℝ) (mu : m → ℝ) : Prop :=
  0 ≤ z - lam ⬝ᵥ b - mu ⬝ᵥ u ∧ lam - y = 0 ∧
  cb • onesVec n ≤ Dᵀ *ᵥ lam + Wᵀ *ᵥ mu ∧
  (-cs) • onesVec n ≤ -(Dᵀ *ᵥ lam) - Wᵀ *ᵥ mu

lemma isLiteralPaperLPFeasible_def {T_idx m n : Type*} [Fintype T_idx] [Fintype m]
    (D : Matrix T_idx n ℝ) (b : T_idx → ℝ) (W : Matrix m n ℝ) (u : m → ℝ) (cb cs : ℝ)
    (y : T_idx → ℝ) (z : ℝ) (lam : T_idx → ℝ) (mu : m → ℝ) :
    IsLiteralPaperLPFeasible D b W u cb cs y z lam mu =
      (0 ≤ z - lam ⬝ᵥ b - mu ⬝ᵥ u ∧ lam - y = 0 ∧
        cb • onesVec n ≤ Dᵀ *ᵥ lam + Wᵀ *ᵥ mu ∧
        (-cs) • onesVec n ≤ -(Dᵀ *ᵥ lam) - Wᵀ *ᵥ mu) := by rfl

private def unitBoxW : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![1], ![-1]]

private def unitBoxU : Fin 2 → ℝ :=
  ![1, 0]

private lemma isBounded_unitBox :
    Bornology.IsBounded (Matrix.matrixPolyhedron unitBoxW unitBoxU) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  fin_cases i
  have h0 := hp 0
  have h1 := hp 1
  simp only [unitBoxW, unitBoxU, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul] at h0 h1
  change ‖p 0‖ ≤ 1
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, h0⟩

private lemma box_lt_unitBox (b : Fin 1 → ℝ) :
    aggPowerLower (1 : Matrix (Fin 1) (Fin 1) ℝ) b unitBoxW unitBoxU 0 <
      aggPowerUpper (1 : Matrix (Fin 1) (Fin 1) ℝ) b unitBoxW unitBoxU 0 := by
  have hp0 : IsCompactDERFeasible unitBoxW unitBoxU 0 := by
    rw [isCompactDERFeasible_iff]
    intro i; fin_cases i <;> norm_num [unitBoxW, unitBoxU, Matrix.mulVec_zero]
  have hp1 : IsCompactDERFeasible unitBoxW unitBoxU 1 := by
    rw [isCompactDERFeasible_iff]
    intro i; fin_cases i <;>
      norm_num [unitBoxW, unitBoxU, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  refine aggPowerLower_lt_aggPowerUpper_of_lt isBounded_unitBox hp0 hp1 (t := 0) ?_
  simp [aggregateSubstationPower_apply, Matrix.mulVec_zero, Matrix.one_mulVec]

/-- **Source erratum witness 1 (sign of $\boldsymbol{\lambda}^\top \mathbf{b}$)**: on the bounded
1-step, 1-DER box $0 \le p \le 1$ (`Bornology.IsBounded (Matrix.matrixPolyhedron W u)` and
$\underline{p}^0_0 < \bar{p}^0_0$) with $p^0 = p + 2$ and $0 < c_b = 1 < c_s = 2$, even when
$\boldsymbol{\mu} \ge \mathbf{0}$ is enforced, the literal printed constraint
$z - \boldsymbol{\lambda}^\top \mathbf{b} - \boldsymbol{\mu}^\top \mathbf{u} \ge 0$ fails in both
directions. -/
theorem exists_counterexample_literal_eq_linear_sign_b :
    ∃ (D : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ)
      (W : Matrix (Fin 2) (Fin 1) ℝ) (u : Fin 2 → ℝ) (cb cs : ℝ),
      0 < cb ∧ cb < cs ∧
      Bornology.IsBounded (Matrix.matrixPolyhedron W u) ∧
      (orthogDisaggSet D b W u).Nonempty ∧
      aggPowerLower D b W u 0 < aggPowerUpper D b W u 0 ∧
      (∃ (y₁ : Fin 1 → ℝ) (z₁ : ℝ) (lam₁ : Fin 1 → ℝ) (mu₁ : Fin 2 → ℝ),
        0 ≤ mu₁ ∧ IsLiteralPaperLPFeasible D b W u cb cs y₁ z₁ lam₁ mu₁ ∧
        ¬ IsRobustLinearFeasibleOrthog D b W u cb cs y₁ z₁) ∧
      (∃ (y₂ : Fin 1 → ℝ) (z₂ : ℝ),
        IsRobustLinearFeasibleOrthog D b W u cb cs y₂ z₂ ∧
        IsRobustLinearFeasible D b W u cb cs y₂ z₂ ∧
        ¬ ∃ (lam₂ : Fin 1 → ℝ) (mu₂ : Fin 2 → ℝ),
          0 ≤ mu₂ ∧ IsLiteralPaperLPFeasible D b W u cb cs y₂ z₂ lam₂ mu₂) := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := ![2]
  have hu_nn : 0 ≤ unitBoxU := by intro i; fin_cases i <;> norm_num [unitBoxU]
  have hmem0 : (b, (0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ orthogDisaggSet D b unitBoxW unitBoxU :=
    (zero_mem_orthogDisaggSet_iff).mpr hu_nn
  refine ⟨D, b, unitBoxW, unitBoxU, 1, 2, by norm_num, by norm_num, isBounded_unitBox,
    ⟨(b, 0, 0), hmem0⟩, box_lt_unitBox b, ?_, ?_⟩
  · refine ⟨![-1], 1, ![-1], ![2, 0], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    · refine ⟨by norm_num [b, unitBoxU, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two],
        by simp, ?_, ?_⟩
      · intro j; fin_cases j
        norm_num [D, unitBoxW, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_one,
          Fin.sum_univ_two]
      · intro j; fin_cases j
        norm_num [D, unitBoxW, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_one,
          Fin.sum_univ_two]
    · intro hfeas
      have hle := (isRobustLinearFeasibleOrthog_iff.mp hfeas) (b, 0, 0) hmem0
      norm_num [customerPayment_def, linearCostCurve_apply, b, dotProduct, Fin.sum_univ_one] at hle
  · have hlp : IsSingleStageLPFeasible D b unitBoxW unitBoxU 1 2 ![1] (-2) ![1] 0 := by
      rw [isSingleStageLPFeasible_iff, isLinearDualFeasible_iff]
      refine ⟨by norm_num [linearDualObj_apply, b, unitBoxU, dotProduct, Fin.sum_univ_one],
        by simp, le_rfl, ?_, ?_⟩
      · intro j; fin_cases j
        norm_num [D, unitBoxW, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_one,
          Fin.sum_univ_two]
      · intro j; fin_cases j
        norm_num [D, unitBoxW, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_one,
          Fin.sum_univ_two]
    refine ⟨![1], -2,
      (isRobustLinearFeasible_of_isSingleStageLPFeasible hlp).to_orthog,
      isRobustLinearFeasible_of_isSingleStageLPFeasible hlp, ?_⟩
    rintro ⟨lam₂, mu₂, hmu₂, hobj, hlam, _, _⟩
    have hlam_eq : lam₂ 0 = 1 := by
      have h0 := congrFun hlam 0; simp at h0; linarith
    have hmu0 : 0 ≤ mu₂ 0 := hmu₂ 0
    simp only [b, unitBoxU, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hlam_eq, mul_one, mul_zero, add_zero] at hobj
    linarith

/-- **Source erratum witness 2 (omission of $\boldsymbol{\mu} \ge \mathbf{0}$)**: on the bounded
1-step, 1-DER box $0 \le p \le 1$ (`Bornology.IsBounded (Matrix.matrixPolyhedron W u)` and
$\underline{p}^0_0 < \bar{p}^0_0$) with $\mathbf{b} = \mathbf{0}$ and $0 < c_b = 1 < c_s = 2$,
omitting $\boldsymbol{\mu} \ge \mathbf{0}$ allows $(y, z) = (0, -1)$ to satisfy both
`IsLiteralPaperLPFeasible` and `0 ≤ linearDualObj` even though $(y, z)$ is not robustly feasible
over $\mathcal{D}^+$. -/
theorem exists_counterexample_literal_eq_linear_missing_mu_nonneg :
    ∃ (D : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ)
      (W : Matrix (Fin 2) (Fin 1) ℝ) (u : Fin 2 → ℝ) (cb cs : ℝ)
      (y : Fin 1 → ℝ) (z : ℝ) (lam : Fin 1 → ℝ) (mu : Fin 2 → ℝ),
      0 < cb ∧ cb < cs ∧ b = 0 ∧
      Bornology.IsBounded (Matrix.matrixPolyhedron W u) ∧
      (orthogDisaggSet D b W u).Nonempty ∧
      aggPowerLower D b W u 0 < aggPowerUpper D b W u 0 ∧
      IsLiteralPaperLPFeasible D b W u cb cs y z lam mu ∧
      0 ≤ linearDualObj b u z lam mu ∧
      ¬ IsRobustLinearFeasibleOrthog D b W u cb cs y z := by
  let D : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := 0
  have hu_nn : 0 ≤ unitBoxU := by intro i; fin_cases i <;> norm_num [unitBoxU]
  have hmem0 : (b, (0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ orthogDisaggSet D b unitBoxW unitBoxU :=
    (zero_mem_orthogDisaggSet_iff).mpr hu_nn
  refine ⟨D, b, unitBoxW, unitBoxU, 1, 2, 0, -1, 0, ![-1, -2],
    by norm_num, by norm_num, rfl, isBounded_unitBox, ⟨(b, 0, 0), hmem0⟩, box_lt_unitBox b,
    ?_, ?_, ?_⟩
  · refine ⟨by norm_num [b, unitBoxU, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two],
      by simp, ?_, ?_⟩
    · intro j; fin_cases j
      norm_num [D, unitBoxW, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
    · intro j; fin_cases j
      norm_num [D, unitBoxW, onesVec_apply, mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
  · norm_num [linearDualObj_apply, b, unitBoxU, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two]
  · intro hfeas
    have hle := (isRobustLinearFeasibleOrthog_iff.mp hfeas) (b, 0, 0) hmem0
    norm_num [customerPayment_def, linearCostCurve_apply, b, dotProduct, Fin.sum_univ_one] at hle

end Papers.arxiv_2207_12685

