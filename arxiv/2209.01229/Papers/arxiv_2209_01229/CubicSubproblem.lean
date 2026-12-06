module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Garner, Gilad Lerman, Shuzhong Zhang,
   "Cubic-Regularized Newton for Spectral Constrained Matrix Optimization and its Application to
   Fairness", arXiv:2209.01229 (v1), https://arxiv.org/abs/2209.01229. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01229.SubspaceVecBasis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Cubic-Regularized Subproblem, Optimality Conditions, and Spectral Potential

This module formalizes under standard Lean axioms the vectorized cubic-regularized Newton
subproblem, global minimizer existence, Nesterov–Polyak first- and second-order optimality
conditions, and the matrix Lipschitz-Hessian, $\epsilon$-stationarity, gradient, and potential
lemmas.

## Main declarations

- `Papers.arxiv_2209_01229.crnVecGrad`, `Papers.arxiv_2209_01229.crnVecHess`,
  `Papers.arxiv_2209_01229.crnModel`,
  `Papers.arxiv_2209_01229.exists_vecCubicSubproblem_min`,
  `Papers.arxiv_2209_01229.exists_crnNextSubproblem_min`,
  `Papers.arxiv_2209_01229.vecCubicSubproblemObj_firstOrder_opt`,
  `Papers.arxiv_2209_01229.vecCubicSubproblemObj_secondOrder_opt`,
  `Papers.arxiv_2209_01229.crnModel_firstOrder_opt`,
  `Papers.arxiv_2209_01229.norm_le_div_minSymmEigenvalue_of_vecCubicSubproblem_min`: global
  minimizer existence and Nesterov–Polyak first/second-order optimality conditions.
- `Papers.arxiv_2209_01229.hasLipschitzHessian_iff_crnVecHess_lip`,
  `Papers.arxiv_2209_01229.isSecondOrderStationary_iff_vec`,
  `Papers.arxiv_2209_01229.grad_bdd_of_crnModel_min`,
  `Papers.arxiv_2209_01229.crnPotential`, `Papers.arxiv_2209_01229.subspacePotential`,
  `Papers.arxiv_2209_01229.isSecondOrderStationary_of_crnPotential_le`,
  `Papers.arxiv_2209_01229.potential_func_bdd`,
- `Papers.arxiv_2209_01229.subspacePotential_le_norm_of_crnModel_min`: matrix Lipschitz-Hessian
  equivalence, vectorized $\epsilon$-stationarity equivalence, gradient bound, and
  potential-function bound.
- `Papers.arxiv_2209_01229.subspacePotential_printed_max_counterexample`: counterexample on
  $\mathcal{S}^{2 \times 2}$ refuting the Appendix C (`arxiv_main.tex:1259`) printed `max` / `-2ε`
  potential threshold.

## Source correspondence

Anchored to `arxiv_main.tex` (`arXiv:2209.01229v1`):

- Appendix C Part 1 (lines 1168–1290, 1340–1342, Equations (47)–(53) and potential definition
  at line 1257):
  `crnVecGrad`, `crnVecHess`, `crnModel`, `exists_vecCubicSubproblem_min`,
  `exists_crnNextSubproblem_min`, `vecCubicSubproblemObj_firstOrder_opt`,
  `vecCubicSubproblemObj_secondOrder_opt`, `hasLipschitzHessian_iff_crnVecHess_lip`,
  `isSecondOrderStationary_iff_vec`, `grad_bdd_of_crnModel_min`, `crnPotential`,
  `isSecondOrderStationary_of_crnPotential_le`, `potential_func_bdd`.

## Formalization Notes

- In Appendix C (`arxiv_main.tex:1259`), the prose criterion following the definition of
  $\mu_M(X)$ writes $\mu_M(X) \leq \max\{\sqrt{2\epsilon / (L+M)}, -2\epsilon / (2L+M)\}$ with
  `max` instead of `min` and `-2ε` instead of `2√ε`. Since $\mu_M(X)$ is a maximum of the
  gradient and minimum-eigenvalue terms and second-order $\epsilon$-stationarity requires both
  $\|b_X\|_2 \leq \epsilon$ and $\lambda_{\min}(A_X) \geq -\sqrt{\epsilon}$, the sharp sufficient
  condition is $\mu_M(X) \leq \min\{\sqrt{2\epsilon / (L+M)}, 2\sqrt{\epsilon} / (2L+M)\}$,
  formalized in `isSecondOrderStationary_of_crnPotential_le` and
  `isSecondOrderStationary_of_subspacePotential_le`. The printed `max` / `-2ε` bound (and even
  `max` with `2√ε`) is refuted on $\mathcal{S}^{2 \times 2}$ by
  `subspacePotential_printed_max_counterexample`.
-/

public section

noncomputable section

open Filter Set Topology Metric
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2209_01229

/-! ### Vectorized CRN Subproblem, Global Minimizer Existence, and Optimality Conditions -/

/-- Vectorized gradient $b_X := B^\top \mathrm{vec}(\nabla F(X)) \in \mathbb{R}^d$. -/
@[expose, nolint defsWithUnderscore]
def crnVecGrad {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) (F : V → ℝ) (X : V) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Bᵀ *ᵥ Matrix.vec (matGrad F X : Matrix (Fin n) (Fin n) ℝ))

/-- Unfolding identity for `crnVecGrad`. -/
theorem crnVecGrad_def {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) (F : V → ℝ) (X : V) :
    (crnVecGrad B F X).ofLp = Bᵀ *ᵥ Matrix.vec (matGrad F X : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Vectorized Hessian $A_X := B^\top A(X) B \in \mathbb{R}^{d \times d}$. -/
@[expose, nolint defsWithUnderscore]
def crnVecHess {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) (F : V → ℝ) (X : V) :
    Matrix (Fin d) (Fin d) ℝ :=
  Bᵀ * hessianVecMatrix F X * B

/-- Unfolding identity for `crnVecHess`. -/
theorem crnVecHess_def {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) (F : V → ℝ) (X : V) :
    crnVecHess B F X = Bᵀ * hessianVecMatrix F X * B := rfl

/-- Symmetry of $A_X = B^\top A(X) B$ when $F \in C^2(V)$. -/
theorem crnVecHess_isSymm {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V) :
    (crnVecHess B F X).IsSymm := by
  rw [crnVecHess_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (hessianVecMatrix_isSymm hF X).eq, Matrix.mul_assoc]

/-- Quadratic-form identity for $A_X$: whenever `B *ᵥ z = vec H` ($H \in V$),
$z_1^\top A_X z_2 = \langle \nabla^2 F(X)[H_1], H_2 \rangle = D^2 F(X)[H_1, H_2]$. -/
theorem dotProduct_crnVecHess_mulVec {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {B : Matrix (Fin n × Fin n) (Fin d) ℝ} {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V)
    {H₁ H₂ : V} {z₁ z₂ : Fin d → ℝ}
    (hz₁ : B *ᵥ z₁ = Matrix.vec (H₁ : Matrix (Fin n) (Fin n) ℝ))
    (hz₂ : B *ᵥ z₂ = Matrix.vec (H₂ : Matrix (Fin n) (Fin n) ℝ)) :
    z₁ ⬝ᵥ (crnVecHess B F X *ᵥ z₂) = matDirDeriv2 F X H₁ H₂ := by
  rw [crnVecHess_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hz₁, hz₂,
    vec_dotProduct_hessianVecMatrix_mulVec hF]

/-- Uniqueness of $A_X$: for every ambient matrix $A_{\mathrm{amb}} \in \mathbb{R}^{n^2 \times n^2}$
representing $\nabla^2 F(X)$ on $V$ via
$\mathrm{vec}(\nabla^2 F(X)[H]) = A_{\mathrm{amb}} \mathrm{vec}(H)$,
we have $B^\top A_{\mathrm{amb}} B = A_X$. -/
theorem mul_subspaceVecBasis_eq_crnVecHess {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V)
    {A_amb : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ}
    (hA : ∀ H : V, Matrix.vec (matHessian F X H : Matrix (Fin n) (Fin n) ℝ) =
      A_amb *ᵥ Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ)) :
    Bᵀ * A_amb * B = crnVecHess B F X := by
  ext i j
  have hi : B *ᵥ Pi.single i (1 : ℝ) ∈
      {v : Fin n × Fin n → ℝ | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v} := by
    rw [← hB.2]; exact ⟨Pi.single i 1, rfl⟩
  have hj : B *ᵥ Pi.single j (1 : ℝ) ∈
      {v : Fin n × Fin n → ℝ | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v} := by
    rw [← hB.2]; exact ⟨Pi.single j 1, rfl⟩
  obtain ⟨H₁, hH₁⟩ := hi; obtain ⟨H₂, hH₂⟩ := hj
  have h1 : (Bᵀ * A_amb * B) i j =
      Pi.single i (1 : ℝ) ⬝ᵥ ((Bᵀ * A_amb * B) *ᵥ Pi.single j 1) := by
    rw [Matrix.mulVec_single_one, dotProduct_comm]
    change (Bᵀ * A_amb * B) i j = (fun k ↦ (Bᵀ * A_amb * B) k j) ⬝ᵥ Pi.single i 1
    rw [dotProduct_single_one]
  have h2 : crnVecHess B F X i j =
      Pi.single i (1 : ℝ) ⬝ᵥ (crnVecHess B F X *ᵥ Pi.single j 1) := by
    rw [Matrix.mulVec_single_one, dotProduct_comm]
    change crnVecHess B F X i j = (fun k ↦ crnVecHess B F X k j) ⬝ᵥ Pi.single i 1
    rw [dotProduct_single_one]
  rw [h1, h2, dotProduct_crnVecHess_mulVec hF X hH₁.symm hH₂.symm, matDirDeriv2_def,
    Submodule.coe_inner, frobenius_real_inner_eq_trace, ← Matrix.vec_dotProduct_vec,
    Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_transpose,
    ← hH₁, ← hH₂, ← hA H₂, Matrix.vec_dotProduct_vec, ← frobenius_real_inner_eq_trace,
    ← Submodule.coe_inner, ← matDirDeriv2_def, matDirDeriv2_symm hF X H₂ H₁, matDirDeriv2_def,
    Submodule.coe_inner, frobenius_real_inner_eq_trace, ← Matrix.vec_dotProduct_vec]

/-- Norm preservation $\|b_X\|_2 = \|\nabla F(X)\|_F$ when `IsSubspaceVecBasis V B`. -/
theorem norm_crnVecGrad {n d : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {B : Matrix (Fin n × Fin n) (Fin d) ℝ} (hB : IsSubspaceVecBasis V B)
    (F : V → ℝ) (X : V) :
    ‖crnVecGrad B F X‖ = ‖matGrad F X‖ := by
  obtain ⟨z, hz, -⟩ := hB.existsUnique_coord (matGrad F X)
  have hz' : z = (crnVecGrad B F X).ofLp := by
    rw [crnVecGrad_def]; exact hB.coord_eq_transpose_mulVec hz
  have hz'' :
      B *ᵥ (crnVecGrad B F X).ofLp = Matrix.vec (matGrad F X : Matrix (Fin n) (Fin n) ℝ) :=
    hz' ▸ hz
  exact (hB.norm_sub_eq_norm_of_mulVec hz'').symm

/-- Cubic-regularized Newton subproblem model at $X \in V$:
$m_M(X; Y) := \langle \nabla F(X), Y - X \rangle +
\frac{1}{2}\langle \nabla^2 F(X)[Y - X], Y - X \rangle + \frac{M}{6}\|Y - X\|_F^3$. -/
@[expose, nolint defsWithUnderscore]
def crnModel {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (M : ℝ) (X Y : V) : ℝ :=
  ⟪matGrad F X, Y - X⟫_ℝ + (1 / 2) * ⟪matHessian F X (Y - X), Y - X⟫_ℝ +
    (M / 6) * ‖Y - X‖ ^ 3

/-- Unfolding identity for `crnModel`. -/
theorem crnModel_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (M : ℝ) (X Y : V) :
    crnModel F M X Y =
      ⟪matGrad F X, Y - X⟫_ℝ + (1 / 2) * ⟪matHessian F X (Y - X), Y - X⟫_ℝ +
        (M / 6) * ‖Y - X‖ ^ 3 := rfl

/-- When $F \in C^2(V)$, `crnModel F M X Y` equals
`matCubicSubproblemObj (matGrad F X) (fderiv ℝ (matGrad F) X).toLinearMap M (Y - X)`. -/
theorem crnModel_eq_matCubicSubproblemObj {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (M : ℝ) (X Y : V) :
    crnModel F M X Y =
      matCubicSubproblemObj (matGrad F X) (fderiv ℝ (matGrad F) X).toLinearMap M (Y - X) := by
  rw [crnModel_def, matCubicSubproblemObj_def, matHessian_eq_fderiv_of_contDiff hF]; rfl

/-- Vectorized objective equality for the cubic-regularized Newton subproblem. -/
theorem crnModel_eq_vecCubicSubproblemObj {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (M : ℝ) (X : V)
    {H : V} {z : EuclideanSpace ℝ (Fin d)}
    (hz : B *ᵥ z.ofLp = Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ)) :
    crnModel F M X (X + H) =
      vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M z := by
  rw [crnModel_def, vecCubicSubproblemObj_def, add_sub_cancel_left]
  have h1 : ⟪matGrad F X, H⟫_ℝ = (crnVecGrad B F X).ofLp ⬝ᵥ z.ofLp := by
    rw [Submodule.coe_inner, frobenius_real_inner_eq_trace, ← Matrix.vec_dotProduct_vec,
      ← hz, crnVecGrad_def, ← Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  have h2 : ⟪matHessian F X H, H⟫_ℝ = z.ofLp ⬝ᵥ (crnVecHess B F X *ᵥ z.ofLp) := by
    rw [← matDirDeriv2_def, dotProduct_crnVecHess_mulVec hF X hz hz]
  rw [h1, h2, hB.norm_sub_eq_norm_of_mulVec hz]

/-- Minimizer equivalence between the matrix and vectorized cubic-regularized subproblems:
if $B z = \mathrm{vec}(T - X)$, then $T$ globally minimizes `crnModel F M X` on $V$ iff $z$
globally minimizes `vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M` on
$\mathbb{R}^d$. -/
theorem isMinOn_crnModel_iff_vec {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (M : ℝ) (X T : V)
    {z : EuclideanSpace ℝ (Fin d)}
    (hz : B *ᵥ z.ofLp = Matrix.vec ((T - X : V) : Matrix (Fin n) (Fin n) ℝ)) :
    IsMinOn (crnModel F M X) Set.univ T ↔
      IsMinOn (vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M) Set.univ z := by
  have hT : X + (T - X) = T := add_sub_cancel X T
  simp only [isMinOn_univ_iff]
  have hTz : crnModel F M X T =
      vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M z := by
    simpa only [hT] using crnModel_eq_vecCubicSubproblemObj hB hF M X hz
  rw [hTz]; constructor
  · intro h y
    have hy_mem : B *ᵥ y.ofLp ∈
        {v : Fin n × Fin n → ℝ | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v} := by
      rw [← hB.2]; exact ⟨y.ofLp, rfl⟩
    obtain ⟨H, hH⟩ := hy_mem
    rw [← crnModel_eq_vecCubicSubproblemObj hB hF M X hH.symm]; exact h (X + H)
  · intro h Y
    obtain ⟨y, hy, -⟩ := hB.existsUnique_coord (Y - X)
    let y' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 y
    have hEq := crnModel_eq_vecCubicSubproblemObj hB hF M X (z := y') hy
    rw [add_sub_cancel] at hEq
    rw [hEq]; exact h y'

private lemma continuous_vecCubicSubproblemObj {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (M : ℝ) :
    Continuous (vecCubicSubproblemObj b A M) := by
  have heq : vecCubicSubproblemObj b A M = fun z : EuclideanSpace ℝ (Fin d) ↦
      ⟪b, z⟫_ℝ + (1 / 2) * ⟪A.toEuclideanLin.toContinuousLinearMap z, z⟫_ℝ + (M / 6) * ‖z‖ ^ 3 := by
    ext z
    rw [vecCubicSubproblemObj_def, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm z.ofLp b.ofLp]
    have hAz : (A.toEuclideanLin.toContinuousLinearMap z).ofLp = A *ᵥ z.ofLp := by
      change (A.toEuclideanLin z).ofLp = _; rw [Matrix.toLpLin_apply]
    rw [hAz, dotProduct_comm z.ofLp (A *ᵥ z.ofLp)]
  rw [heq]
  exact ((Continuous.inner continuous_const continuous_id).add
    (continuous_const.mul (Continuous.inner A.toEuclideanLin.toContinuousLinearMap.continuous
      continuous_id))).add (continuous_const.mul (continuous_norm.pow 3))

private lemma exists_forall_le_vecCubic {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ z_star : EuclideanSpace ℝ (Fin d),
      IsMinOn (vecCubicSubproblemObj b A M) Set.univ z_star := by
  let f := vecCubicSubproblemObj b A M
  have hcont : Continuous f := continuous_vecCubicSubproblemObj b A M
  let A_op : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    A.toEuclideanLin.toContinuousLinearMap
  let R : ℝ := 1 + (6 / M) * (‖b‖ + (1 / 2) * ‖A_op‖)
  have hR_pos : 0 < R := by positivity
  have hsub : {z : EuclideanSpace ℝ (Fin d) | f z ≤ f 0} ⊆ Metric.closedBall 0 R := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hgt
    have hz_pos : 0 < ‖z‖ := hR_pos.trans hgt
    have hf0 : f 0 = 0 := by simp [f, vecCubicSubproblemObj_def]
    have hlin : |b.ofLp ⬝ᵥ z.ofLp| ≤ ‖b‖ * ‖z‖ := by
      have hbz : b.ofLp ⬝ᵥ z.ofLp = ⟪b, z⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rw [hbz]; exact abs_real_inner_le_norm b z
    have hquad : |z.ofLp ⬝ᵥ (A *ᵥ z.ofLp)| ≤ ‖A_op‖ * ‖z‖ ^ 2 := by
      have hin : z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) = ⟪A_op z, z⟫_ℝ := by
        rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        have hAz : (A_op z).ofLp = A *ᵥ z.ofLp := by
          change (A.toEuclideanLin z).ofLp = _; rw [Matrix.toLpLin_apply]
        rw [hAz]
      rw [hin]
      calc |⟪A_op z, z⟫_ℝ| ≤ ‖A_op z‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A_op‖ * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (A_op.le_opNorm z) (norm_nonneg z)
        _ = ‖A_op‖ * ‖z‖ ^ 2 := by ring
    have hlow : (M / 6) * ‖z‖ ^ 3 - ‖b‖ * ‖z‖ - (1 / 2) * ‖A_op‖ * ‖z‖ ^ 2 ≤ f z := by
      have h1 := (abs_le.mp hlin).1; have h2 := (abs_le.mp hquad).1
      dsimp only [f]; rw [vecCubicSubproblemObj_def]; linarith
    have h1_lt : 1 < ‖z‖ := by
      have hnonneg : 0 ≤ (6 / M) * (‖b‖ + (1 / 2) * ‖A_op‖) := by positivity
      dsimp only [R] at hgt; linarith
    have hle_mul : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    have hR_mul : (M / 6) * ‖z‖ ^ 3 - ‖b‖ * ‖z‖ - (1 / 2) * ‖A_op‖ * ‖z‖ ^ 2 > 0 := by
      have hcoef : (M / 6) * ‖z‖ > ‖b‖ + (1 / 2) * ‖A_op‖ := by
        have hlt : (6 / M) * (‖b‖ + (1 / 2) * ‖A_op‖) < ‖z‖ := by
          dsimp only [R] at hgt; linarith
        have hlt' := mul_lt_mul_of_pos_left hlt (div_pos hM (by norm_num : (0 : ℝ) < 6))
        have heq : (M / 6) * ((6 / M) * (‖b‖ + (1 / 2) * ‖A_op‖)) =
            ‖b‖ + (1 / 2) * ‖A_op‖ := by field_simp [hM.ne']
        linarith
      have hsq : ‖z‖ ^ 2 > 0 := sq_pos_of_pos hz_pos
      have hcube : (M / 6) * ‖z‖ ^ 3 = ((M / 6) * ‖z‖) * ‖z‖ ^ 2 := by ring
      have hsub1 : (‖b‖ + (1 / 2) * ‖A_op‖) * ‖z‖ ^ 2 < (M / 6) * ‖z‖ ^ 3 := by
        rw [hcube]; exact mul_lt_mul_of_pos_right hcoef hsq
      have hsub2 : ‖b‖ * ‖z‖ + (1 / 2) * ‖A_op‖ * ‖z‖ ^ 2 ≤
          (‖b‖ + (1 / 2) * ‖A_op‖) * ‖z‖ ^ 2 := by
        have : ‖b‖ * ‖z‖ ≤ ‖b‖ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_left hle_mul (norm_nonneg b)
        linarith
      linarith
    rw [Set.mem_ofPred_eq] at hz; linarith
  have hbdd : Bornology.IsBounded {z : EuclideanSpace ℝ (Fin d) | f z ≤ f 0} :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R)).subset hsub
  obtain ⟨z_star, hz_star⟩ := hcont.exists_forall_le_of_isBounded 0 hbdd
  exact ⟨z_star, isMinOn_univ_iff.mpr hz_star⟩

/-- Existence of a global minimizer for `vecCubicSubproblemObj` whenever $M > 0$. -/
theorem exists_vecCubicSubproblem_min {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) {M : ℝ} (hM : 0 < M) :
    ∃ z_star : EuclideanSpace ℝ (Fin d),
      IsMinOn (vecCubicSubproblemObj b A M) Set.univ z_star :=
  exists_forall_le_vecCubic b A hM

/-- Existence of a global minimizer $T_M(X) \in V$ for the cubic-regularized matrix subproblem
whenever $F \in C^2(V)$ and $M > 0$. -/
theorem exists_crnNextSubproblem_min {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) {M : ℝ} (hM : 0 < M) (X : V) :
    ∃ T : V, IsMinOn (crnModel F M X) Set.univ T := by
  let B := subspaceVecBasis V
  have hB := subspaceVecBasis_spec V
  obtain ⟨z_star, hz_star⟩ :=
    exists_vecCubicSubproblem_min (crnVecGrad B F X) (crnVecHess B F X) hM
  have hmem : B *ᵥ z_star.ofLp ∈
      {v : Fin n × Fin n → ℝ | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v} := by
    rw [← hB.2]; exact ⟨z_star.ofLp, rfl⟩
  obtain ⟨H, hH⟩ := hmem
  refine ⟨X + H, ?_⟩
  have hz_sub : B *ᵥ z_star.ofLp =
      Matrix.vec (((X + H) - X : V) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [add_sub_cancel_left]; exact hH.symm
  exact (isMinOn_crnModel_iff_vec hB hF M X (X + H) hz_sub).mpr hz_star

private lemma hasFDerivAt_vecCubicSubproblemObj {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (M : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (vecCubicSubproblemObj b A M)
      (innerSL ℝ (b + WithLp.toLp 2 (A *ᵥ z.ofLp) + ((M / 2) * ‖z‖) • z)) z := by
  have h1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ b.ofLp ⬝ᵥ x.ofLp)
      (innerSL ℝ b) z := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ b.ofLp ⬝ᵥ x.ofLp) = fun x ↦ ⟪b, x⟫_ℝ := by
      ext x; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [hfun]; exact (innerSL ℝ b).hasFDerivAt
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)))
      (innerSL ℝ (WithLp.toLp 2 (A *ᵥ z.ofLp))) z := by
    let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      A.toEuclideanLin.toContinuousLinearMap
    have hsym : (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_isSymm hA)
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp))) =
        fun x ↦ (1 / 2 : ℝ) * ⟪T x, x⟫_ℝ := by
      ext x
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      have hAx : (T x).ofLp = A *ᵥ x.ofLp := by
        change (A.toEuclideanLin x).ofLp = _; rw [Matrix.toLpLin_apply]
      rw [hAx]
    rw [hfun]
    have hT := (hsym.hasStrictFDerivAt_reApplyInnerSelf z).hasFDerivAt.const_mul (1 / 2 : ℝ)
    refine hT.congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, two_smul]
    change (1 / 2 : ℝ) * (⟪T z, w⟫_ℝ + ⟪T z, w⟫_ℝ) = ⟪WithLp.toLp 2 (A *ᵥ z.ofLp), w⟫_ℝ
    have hTz : T z = WithLp.toLp 2 (A *ᵥ z.ofLp) := by
      apply WithLp.ofLp_injective 2
      change (A.toEuclideanLin z).ofLp = A *ᵥ z.ofLp
      rw [Matrix.toLpLin_apply]
    rw [hTz]; ring
  have h3 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (M / 6) * ‖x‖ ^ 3)
      (innerSL ℝ (((M / 2) * ‖z‖) • z)) z := by
    have hpow : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (3 : ℝ))
        (((3 : ℝ) * ‖z‖ ^ ((3 : ℝ) - 2)) • innerSL ℝ z) z :=
      hasFDerivAt_norm_rpow z (by norm_num : (1 : ℝ) < 3)
    have hpow' : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) ↦ (M / 6) * ‖x‖ ^ (3 : ℝ))
        ((M / 6) • (((3 : ℝ) * ‖z‖ ^ ((3 : ℝ) - 2)) • innerSL ℝ z)) z := hpow.const_mul (M / 6)
    have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ (M / 6) * ‖x‖ ^ (3 : ℕ)) =
        fun x ↦ (M / 6) * ‖x‖ ^ (3 : ℝ) := by
      ext x; exact congrArg ((M / 6) * ·) (Real.rpow_natCast ‖x‖ 3).symm
    rw [hfun]
    refine hpow'.congr_fderiv ?_
    ext w
    have h32 : (3 : ℝ) - 2 = 1 := by norm_num
    rw [h32, Real.rpow_one]
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
    ring
  have hsum := (h1.add h2).add h3
  refine hsum.congr_fderiv ?_
  ext w
  simp only [add_apply, innerSL_apply_apply, inner_add_left]

/-- First-order optimality condition for any global minimizer $z^*$ of
`vecCubicSubproblemObj b A M` with symmetric $A$:
$b + A z^* + \frac{M}{2}\|z^*\| z^* = 0$. -/
theorem vecCubicSubproblemObj_firstOrder_opt {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (M : ℝ) {z_star : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (vecCubicSubproblemObj b A M) Set.univ z_star) :
    b.ofLp + A *ᵥ z_star.ofLp + ((M / 2) * ‖z_star‖) • z_star.ofLp = 0 := by
  have hloc : IsLocalMin (vecCubicSubproblemObj b A M) z_star :=
    isMinOn_univ_iff.mp hmin |> fun h ↦ Filter.Eventually.of_forall h
  have hf0 := hloc.hasFDerivAt_eq_zero (hasFDerivAt_vecCubicSubproblemObj b A hA M z_star)
  have hvec : b + WithLp.toLp 2 (A *ᵥ z_star.ofLp) + ((M / 2) * ‖z_star‖) • z_star = 0 := by
    apply (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [map_zero]; exact hf0
  exact congrArg WithLp.ofLp hvec

private lemma vecCubicSubproblemObj_diff_eq_of_firstOrder {d : ℕ}
    (b : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm)
    (M : ℝ) (z_star : EuclideanSpace ℝ (Fin d))
    (h1 : b.ofLp + A *ᵥ z_star.ofLp + ((M / 2) * ‖z_star‖) • z_star.ofLp = 0)
    (z : EuclideanSpace ℝ (Fin d)) (hnorm : ‖z‖ = ‖z_star‖) :
    vecCubicSubproblemObj b A M z - vecCubicSubproblemObj b A M z_star =
      (1 / 2) * ((z.ofLp - z_star.ofLp) ⬝ᵥ
        ((A + ((M / 2) * ‖z_star‖) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
          (z.ofLp - z_star.ofLp))) := by
  have hb : b.ofLp = -(A *ᵥ z_star.ofLp + ((M / 2) * ‖z_star‖) • z_star.ofLp) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using h1)
  have hsym : z.ofLp ⬝ᵥ (A *ᵥ z_star.ofLp) = z_star.ofLp ⬝ᵥ (A *ᵥ z.ofLp) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq,
      dotProduct_comm]
  have hzz : z.ofLp ⬝ᵥ z.ofLp = z_star.ofLp ⬝ᵥ z_star.ofLp := by
    have hsq : ‖z‖ ^ 2 = ‖z_star‖ ^ 2 := by rw [hnorm]
    simpa only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] using hsq
  have hlin1 : b.ofLp ⬝ᵥ z.ofLp =
      -(z_star.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) - ((M / 2) * ‖z_star‖) * (z_star.ofLp ⬝ᵥ z.ofLp) := by
    rw [hb, neg_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_comm _ z.ofLp, hsym, dotProduct_comm]; ring
  have hlin2 : b.ofLp ⬝ᵥ z_star.ofLp =
      -(z_star.ofLp ⬝ᵥ (A *ᵥ z_star.ofLp)) -
        ((M / 2) * ‖z_star‖) * (z_star.ofLp ⬝ᵥ z_star.ofLp) := by
    rw [hb, neg_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm]; ring
  have hrhs : (1 / 2) * ((z.ofLp - z_star.ofLp) ⬝ᵥ
      ((A + ((M / 2) * ‖z_star‖) • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ (z.ofLp - z_star.ofLp))) =
      (1 / 2) * (z.ofLp ⬝ᵥ (A *ᵥ z.ofLp) - 2 * (z_star.ofLp ⬝ᵥ (A *ᵥ z.ofLp)) +
        z_star.ofLp ⬝ᵥ (A *ᵥ z_star.ofLp)) +
      (1 / 2) * ((M / 2) * ‖z_star‖) *
        (2 * (z_star.ofLp ⬝ᵥ z_star.ofLp) - 2 * (z_star.ofLp ⬝ᵥ z.ofLp)) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_eq_mul, hsym, hzz, dotProduct_comm z.ofLp z_star.ofLp]
    ring
  rw [vecCubicSubproblemObj_def, vecCubicSubproblemObj_def, hnorm, hlin1, hlin2, hrhs]; ring

/-- Nesterov–Polyak second-order optimality condition: at any global minimizer $z^*$ of
`vecCubicSubproblemObj b A M` ($A^\top = A$), the shifted Hessian
$A + \frac{M}{2}\|z^*\| I_d$ is positive semidefinite. -/
theorem vecCubicSubproblemObj_secondOrder_opt {d : ℕ} (b : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) (M : ℝ) {z_star : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (vecCubicSubproblemObj b A M) Set.univ z_star) :
    (A + ((M / 2) * ‖z_star‖) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
  have hsymm : (A + ((M / 2) * ‖z_star‖) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian :=
    isHermitian_of_isSymm (hA.add (Matrix.isSymm_one.smul _))
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun w ↦ ?_
  rw [star_trivial]
  have h1 := vecCubicSubproblemObj_firstOrder_opt b A hA M hmin
  let wL : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  by_cases hz0 : z_star = 0
  · have hb0 : b = 0 := by
      have h1' := h1
      rw [hz0, WithLp.ofLp_zero, Matrix.mulVec_zero, norm_zero, mul_zero, zero_smul,
        add_zero, add_zero] at h1'
      exact WithLp.ofLp_injective 2 h1'
    have hquad_pos : ∀ t : ℝ, 0 < t →
        0 ≤ (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)) + t * ((M / 6) * ‖wL‖ ^ 3) := by
      intro t ht
      have hval := hmin (Set.mem_univ (t • wL))
      change vecCubicSubproblemObj b A M z_star ≤ vecCubicSubproblemObj b A M (t • wL) at hval
      have hval0 : vecCubicSubproblemObj b A M z_star = 0 := by
        rw [hz0, vecCubicSubproblemObj_def, WithLp.ofLp_zero, Matrix.mulVec_zero,
          dotProduct_zero, norm_zero]; norm_num
      rw [hval0, vecCubicSubproblemObj_def, hb0, WithLp.ofLp_zero, zero_dotProduct, zero_add]
        at hval
      have hsm : (t • wL).ofLp ⬝ᵥ (A *ᵥ (t • wL).ofLp) = t ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul, wL]; ring
      have hnsm : ‖t • wL‖ ^ 3 = t ^ 3 * ‖wL‖ ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
      rw [hsm, hnsm] at hval
      have hfact : t ^ 2 * ((1 / 2) * (w ⬝ᵥ (A *ᵥ w)) + t * ((M / 6) * ‖wL‖ ^ 3)) =
          (1 / 2) * (t ^ 2 * (w ⬝ᵥ (A *ᵥ w))) + (M / 6) * (t ^ 3 * ‖wL‖ ^ 3) := by ring
      rw [← hfact] at hval
      exact nonneg_of_mul_nonneg_right hval (sq_pos_of_pos ht)
    have ht0 : Tendsto (fun t : ℝ ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)) + t * ((M / 6) * ‖wL‖ ^ 3))
        (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)))) := by
      have hc : Continuous (fun t : ℝ ↦
          (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)) + t * ((M / 6) * ‖wL‖ ^ 3)) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (w ⬝ᵥ (A *ᵥ w)) :=
      ge_of_tendsto ht0 (eventually_nhdsWithin_of_forall fun t ht ↦ hquad_pos t ht)
    simpa only [hz0, norm_zero, mul_zero, zero_smul, add_zero] using
      (by linarith : 0 ≤ w ⬝ᵥ (A *ᵥ w))
  · let H : Matrix (Fin d) (Fin d) ℝ :=
      A + ((M / 2) * ‖z_star‖) • (1 : Matrix (Fin d) (Fin d) ℝ)
    have hnonzero_inner : ∀ u : EuclideanSpace ℝ (Fin d), u.ofLp ⬝ᵥ z_star.ofLp ≠ 0 →
        0 ≤ u.ofLp ⬝ᵥ (H *ᵥ u.ofLp) := by
      intro u hu
      have hu0 : u ≠ 0 := by intro h0; apply hu; simp [h0]
      have hu_norm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
      let c : ℝ := 2 * (u.ofLp ⬝ᵥ z_star.ofLp) / ‖u‖ ^ 2
      have hc0 : c ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hu) hu_norm_pos.ne'
      let z : EuclideanSpace ℝ (Fin d) := z_star - c • u
      have hnorm_z : ‖z‖ = ‖z_star‖ := by
        have hsq : ‖z‖ ^ 2 = ‖z_star‖ ^ 2 := by
          have hin : ⟪z_star, u⟫_ℝ = u.ofLp ⬝ᵥ z_star.ofLp := by
            rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
              dotProduct_comm]
          rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
            hin]
          have hc_def : c * (u.ofLp ⬝ᵥ z_star.ofLp) = (1 / 2) * (c ^ 2 * ‖u‖ ^ 2) := by
            dsimp only [c]; field_simp [hu_norm_pos.ne']
          linarith
        exact (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg z_star)).mp hsq
      have hdiff := vecCubicSubproblemObj_diff_eq_of_firstOrder b A hA M z_star h1 z hnorm_z
      have hle : 0 ≤ vecCubicSubproblemObj b A M z - vecCubicSubproblemObj b A M z_star :=
        sub_nonneg.mpr (hmin (Set.mem_univ z))
      rw [hdiff] at hle
      have hpos_half : 0 ≤ (z.ofLp - z_star.ofLp) ⬝ᵥ (H *ᵥ (z.ofLp - z_star.ofLp)) := by linarith
      have hsub_u : z.ofLp - z_star.ofLp = (-c) • u.ofLp := by
        simp only [z, WithLp.ofLp_sub, WithLp.ofLp_smul]; ext i; simp [Pi.sub_apply, Pi.smul_apply]
      rw [hsub_u, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul] at hpos_half
      have hcsq : 0 < (-c) * (-c) := mul_self_pos.mpr (neg_ne_zero.mpr hc0)
      have hpos3 : 0 ≤ ((-c) * (-c)) * (u.ofLp ⬝ᵥ (H *ᵥ u.ofLp)) := by linarith
      exact nonneg_of_mul_nonneg_right hpos3 hcsq
    by_cases hwz : w ⬝ᵥ z_star.ofLp = 0
    · have hz_sq_pos : 0 < z_star.ofLp ⬝ᵥ z_star.ofLp := by
        have hsq : z_star.ofLp ⬝ᵥ z_star.ofLp = ‖z_star‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        rw [hsq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz0)
      have hseq : ∀ ε : ℝ, ε ≠ 0 →
          0 ≤ (w + ε • z_star.ofLp) ⬝ᵥ (H *ᵥ (w + ε • z_star.ofLp)) := by
        intro ε hε
        refine hnonzero_inner (wL + ε • z_star) ?_
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
          smul_eq_mul, wL, hwz, zero_add]
        exact mul_ne_zero hε hz_sq_pos.ne'
      have htend : Tendsto (fun ε : ℝ ↦ (w + ε • z_star.ofLp) ⬝ᵥ (H *ᵥ (w + ε • z_star.ofLp)))
          (𝓝[≠] (0 : ℝ)) (𝓝 (w ⬝ᵥ (H *ᵥ w))) := by
        have hcont : Continuous fun ε : ℝ ↦
            (w + ε • z_star.ofLp) ⬝ᵥ (H *ᵥ (w + ε • z_star.ofLp)) := by
          simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          fun_prop
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      change 0 ≤ w ⬝ᵥ (H *ᵥ w)
      exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ hseq ε hε)
    · exact hnonzero_inner wL hwz

/-- Matrix first-order optimality condition: at any global minimizer $T \in V$ of
`crnModel F M X` ($F \in C^2(V)$),
$\nabla F(X) + \nabla^2 F(X)[T - X] + \frac{M}{2}\|T - X\|_F (T - X) = 0$. -/
theorem crnModel_firstOrder_opt {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} (hF : ContDiff ℝ 2 F) (M : ℝ) (X : V) {T : V}
    (hmin : IsMinOn (crnModel F M X) Set.univ T) :
    matGrad F X + matHessian F X (T - X) + ((M / 2) * ‖T - X‖) • (T - X) = 0 := by
  let B := subspaceVecBasis V
  have hB := subspaceVecBasis_spec V
  obtain ⟨z, hz, -⟩ := hB.existsUnique_coord (T - X)
  let zL : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := WithLp.toLp 2 z
  have hmin_z : IsMinOn (vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M)
      Set.univ zL := (isMinOn_crnModel_iff_vec hB hF M X T hz).mp hmin
  have hopt_z := vecCubicSubproblemObj_firstOrder_opt (crnVecGrad B F X) (crnVecHess B F X)
    (crnVecHess_isSymm B hF X) M hmin_z
  have hnorm : ‖zL‖ = ‖T - X‖ := (hB.norm_sub_eq_norm_of_mulVec hz).symm
  rw [hnorm] at hopt_z
  have hmul : B *ᵥ (Bᵀ *ᵥ Matrix.vec (matGrad F X : Matrix (Fin n) (Fin n) ℝ)) =
      Matrix.vec (matGrad F X : Matrix (Fin n) (Fin n) ℝ) := by
    obtain ⟨zb, hzb, -⟩ := hB.existsUnique_coord (matGrad F X)
    have hzbe : zb = Bᵀ *ᵥ Matrix.vec (matGrad F X : Matrix (Fin n) (Fin n) ℝ) :=
      hB.coord_eq_transpose_mulVec hzb
    rwa [← hzbe]
  have hmulH : B *ᵥ (crnVecHess B F X *ᵥ z) =
      Matrix.vec (matHessian F X (T - X) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [crnVecHess_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hz,
      ← vec_matHessian_eq_hessianVecMatrix_mulVec hF X (T - X)]
    obtain ⟨zh, hzh, -⟩ := hB.existsUnique_coord (matHessian F X (T - X))
    have hzhe : zh = Bᵀ *ᵥ Matrix.vec (matHessian F X (T - X) : Matrix (Fin n) (Fin n) ℝ) :=
      hB.coord_eq_transpose_mulVec hzh
    rwa [← hzhe]
  have hB_opt := congrArg (B *ᵥ ·) hopt_z
  rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, crnVecGrad_def, hmul,
    show zL.ofLp = z from rfl, hmulH, hz, Matrix.mulVec_zero, ← Matrix.vec_smul,
    ← Matrix.vec_add, ← Matrix.vec_add, ← SetLike.val_smul, ← Submodule.coe_add,
    ← Submodule.coe_add] at hB_opt
  exact Subtype.ext (Matrix.vec_eq_zero_iff.mp hB_opt)

/-- Step-norm bound: when $\lambda_{\min}(A) > 0$ and $M \geq 0$, any global minimizer $z^*$ of
`vecCubicSubproblemObj b A M` satisfies $\|z^*\| \leq \|b\| / \lambda_{\min}(A)$. -/
theorem norm_le_div_minSymmEigenvalue_of_vecCubicSubproblem_min {d : ℕ} [NeZero d]
    (b : EuclideanSpace ℝ (Fin d)) (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm)
    {M : ℝ} (hM : 0 ≤ M) {z_star : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (vecCubicSubproblemObj b A M) Set.univ z_star)
    (hpos : 0 < minSymmEigenvalue A hA) :
    ‖z_star‖ ≤ ‖b‖ / minSymmEigenvalue A hA := by
  have h1 := vecCubicSubproblemObj_firstOrder_opt b A hA M hmin
  have hdot : z_star.ofLp ⬝ᵥ (-b.ofLp) =
      z_star.ofLp ⬝ᵥ (A *ᵥ z_star.ofLp) + ((M / 2) * ‖z_star‖) * (z_star.ofLp ⬝ᵥ z_star.ofLp) := by
    have hneg : -b.ofLp = A *ᵥ z_star.ofLp + ((M / 2) * ‖z_star‖) • z_star.ofLp :=
      (eq_neg_of_add_eq_zero_right (by simpa only [add_assoc] using h1)).symm
    rw [hneg, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hlow : minSymmEigenvalue A hA * ‖z_star‖ ^ 2 ≤ z_star.ofLp ⬝ᵥ (-b.ofLp) := by
    rw [hdot]
    have hray := minSymmEigenvalue_mul_norm_sq_le_dotProduct A hA z_star
    have hzz : 0 ≤ z_star.ofLp ⬝ᵥ z_star.ofLp := by
      have hsq : z_star.ofLp ⬝ᵥ z_star.ofLp = ‖z_star‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [hsq]; exact sq_nonneg _
    have hcub : 0 ≤ ((M / 2) * ‖z_star‖) * (z_star.ofLp ⬝ᵥ z_star.ofLp) := by positivity
    linarith
  have hup : z_star.ofLp ⬝ᵥ (-b.ofLp) ≤ ‖z_star‖ * ‖b‖ := by
    have hin : z_star.ofLp ⬝ᵥ (-b.ofLp) = -⟪b, z_star⟫_ℝ := by
      rw [dotProduct_neg, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hin]
    calc -⟪b, z_star⟫_ℝ ≤ |⟪b, z_star⟫_ℝ| := neg_le_abs _
      _ ≤ ‖b‖ * ‖z_star‖ := abs_real_inner_le_norm b z_star
      _ = ‖z_star‖ * ‖b‖ := mul_comm _ _
  by_cases hz : z_star = 0
  · rw [hz, norm_zero]; exact div_nonneg (norm_nonneg b) hpos.le
  · have hz_pos : 0 < ‖z_star‖ := norm_pos_iff.mpr hz
    have hmul : minSymmEigenvalue A hA * ‖z_star‖ ≤ ‖b‖ := by nlinarith
    exact (le_div_iff₀ hpos).mpr (by linarith)

/-! ### Lemmas 14–17: Lipschitz Hessian, $\epsilon$-Stationarity, Gradient and Potential Bounds -/

private lemma bilinSphereNorm_sub_eq_l2OpNorm {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X Y : V) :
    bilinSphereNorm (fun H₁ H₂ ↦ matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂) =
      ‖(crnVecHess B F X - crnVecHess B F Y).toEuclideanLin.toContinuousLinearMap‖ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (crnVecHess B F X - crnVecHess B F Y).toEuclideanLin.toContinuousLinearMap
  change bilinSphereNorm (fun H₁ H₂ ↦ matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂) = ‖L‖
  let E := hB.orthonormalBasis
  have hmat : ∀ H₁ H₂ : V, matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂ =
      ⟪L (E.repr H₁), E.repr H₂⟫_ℝ := by
    intro H₁ H₂
    let z₁ := E.repr H₁
    let z₂ := E.repr H₂
    have hz₁ : B *ᵥ z₁.ofLp = Matrix.vec (H₁ : Matrix (Fin n) (Fin n) ℝ) := by
      have hH : H₁ = ∑ k : Fin d, z₁.ofLp k • E k := (E.sum_repr H₁).symm
      rw [hH, Submodule.coe_sum, Matrix.vec_sum]
      ext ij
      rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change B ij k * z₁.ofLp k = ((z₁.ofLp k • E k : V) : Matrix (Fin n) (Fin n) ℝ).vec ij
      rw [SetLike.val_smul, Matrix.vec_smul, Pi.smul_apply, smul_eq_mul,
        hB.vec_orthonormalBasis k, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
        Matrix.col_apply, mul_comm]
    have hz₂ : B *ᵥ z₂.ofLp = Matrix.vec (H₂ : Matrix (Fin n) (Fin n) ℝ) := by
      have hH : H₂ = ∑ k : Fin d, z₂.ofLp k • E k := (E.sum_repr H₂).symm
      rw [hH, Submodule.coe_sum, Matrix.vec_sum]
      ext ij
      rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change B ij k * z₂.ofLp k = ((z₂.ofLp k • E k : V) : Matrix (Fin n) (Fin n) ℝ).vec ij
      rw [SetLike.val_smul, Matrix.vec_smul, Pi.smul_apply, smul_eq_mul,
        hB.vec_orthonormalBasis k, Matrix.mulVec_single, op_smul_eq_smul, one_smul,
        Matrix.col_apply, mul_comm]
    have hdX := dotProduct_crnVecHess_mulVec hF X hz₁ hz₂
    have hdY := dotProduct_crnVecHess_mulVec hF Y hz₁ hz₂
    rw [← hdX, ← hdY]
    have hL_symm : (crnVecHess B F X - crnVecHess B F Y).IsSymm :=
      (crnVecHess_isSymm B hF X).sub (crnVecHess_isSymm B hF Y)
    have hL_inner : ⟪L z₁, z₂⟫_ℝ =
        z₁.ofLp ⬝ᵥ ((crnVecHess B F X - crnVecHess B F Y) *ᵥ z₂.ofLp) := by
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      have hLz : (L z₁).ofLp = (crnVecHess B F X - crnVecHess B F Y) *ᵥ z₁.ofLp := by
        change ((crnVecHess B F X - crnVecHess B F Y).toEuclideanLin z₁).ofLp = _
        rw [Matrix.toLpLin_apply]
      rw [hLz, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hL_symm.eq, dotProduct_comm]
    change z₁.ofLp ⬝ᵥ (crnVecHess B F X *ᵥ z₂.ofLp) -
        z₁.ofLp ⬝ᵥ (crnVecHess B F Y *ᵥ z₂.ofLp) = ⟪L z₁, z₂⟫_ℝ
    rw [hL_inner, Matrix.sub_mulVec, dotProduct_sub]
  let φ : V →L[ℝ] V := (E.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (L.comp E.repr.toContinuousLinearEquiv.toContinuousLinearMap)
  have hbilin : (fun H₁ H₂ ↦ matDirDeriv2 F X H₁ H₂ - matDirDeriv2 F Y H₁ H₂) =
      fun H₁ H₂ ↦ ⟪φ H₁, H₂⟫_ℝ := by
    ext H₁ H₂; rw [hmat H₁ H₂]
    change ⟪L (E.repr H₁), E.repr H₂⟫_ℝ = ⟪E.repr.symm (L (E.repr H₁)), H₂⟫_ℝ
    rw [← E.repr.symm.inner_map_map (L (E.repr H₁)) (E.repr H₂), E.repr.symm_apply_apply]
  rw [hbilin, bilinSphereNorm_inner_clm]
  apply le_antisymm
  · refine φ.opNorm_le_bound (norm_nonneg L) fun H ↦ ?_
    change ‖E.repr.symm (L (E.repr H))‖ ≤ ‖L‖ * ‖H‖
    rw [E.repr.symm.norm_map]; exact (L.le_opNorm (E.repr H)).trans_eq (by rw [E.repr.norm_map])
  · refine L.opNorm_le_bound (norm_nonneg φ) fun z ↦ ?_
    have hz : ‖L z‖ = ‖φ (E.repr.symm z)‖ := by
      change ‖L z‖ = ‖E.repr.symm (L (E.repr (E.repr.symm z)))‖
      rw [E.repr.apply_symm_apply, E.repr.symm.norm_map]
    rw [hz]; exact (φ.le_opNorm (E.repr.symm z)).trans_eq (by rw [E.repr.symm.norm_map])

/-- Vectorized Lipschitz-Hessian equivalence: for $F \in C^2(V)$ and any orthonormal vectorization
basis $B$ of $V$, `HasLipschitzHessian F L` holds iff $L > 0$ and
$\|A_X - A_Y\|_2 \leq L \|X - Y\|_F$ for all $X, Y \in V$. -/
theorem hasLipschitzHessian_iff_crnVecHess_lip {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (L : ℝ) :
    HasLipschitzHessian F L ↔
      0 < L ∧ ∀ X Y : V,
        ‖(crnVecHess B F X - crnVecHess B F Y).toEuclideanLin.toContinuousLinearMap‖ ≤
          L * ‖X - Y‖ := by
  rw [hasLipschitzHessian_iff]
  simp_rw [bilinSphereNorm_sub_eq_l2OpNorm hB hF]

/-- Scoped `Matrix.Norms.L2Operator` formulation of the vectorized Lipschitz-Hessian equivalence:
`HasLipschitzHessian F L ↔ 0 < L ∧ ∀ X Y : V, ‖A_X - A_Y‖_2 ≤ L * ‖X - Y‖_F`. -/
theorem hasLipschitzHessian_iff_crnVecHess_l2_opNorm {n d : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (L : ℝ) :
    HasLipschitzHessian F L ↔
      0 < L ∧ ∀ X Y : V,
        (open scoped Matrix.Norms.L2Operator in ‖crnVecHess B F X - crnVecHess B F Y‖) ≤
          L * ‖X - Y‖ := by
  have heq : ∀ X Y : V,
      (open scoped Matrix.Norms.L2Operator in ‖crnVecHess B F X - crnVecHess B F Y‖) =
        ‖(crnVecHess B F X - crnVecHess B F Y).toEuclideanLin.toContinuousLinearMap‖ :=
      fun X Y ↦ by
    open scoped Matrix.Norms.L2Operator in rw [← Matrix.l2_opNorm_toEuclideanCLM]; rfl
  simp_rw [heq]
  exact hasLipschitzHessian_iff_crnVecHess_lip hB hF L

/-- Vectorized second-order $\epsilon$-stationarity equivalence: for $F \in C^2(V)$ and a
nonempty-dimension orthonormal vectorization basis $B$ (`[NeZero d]`), $X^*$ is a second-order
$\epsilon$-stationary point iff $\epsilon > 0$, $\|b_{X^*}\|_2 \leq \epsilon$, and
$\lambda_{\min}(A_{X^*}) \geq -\sqrt{\epsilon}$. -/
theorem isSecondOrderStationary_iff_vec {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (ε : ℝ) (X_star : V) :
    IsSecondOrderStationary F ε X_star ↔
      0 < ε ∧ ‖crnVecGrad B F X_star‖ ≤ ε ∧
        -Real.sqrt ε ≤
          minSymmEigenvalue (crnVecHess B F X_star) (crnVecHess_isSymm B hF X_star) := by
  rw [isSecondOrderStationary_iff, norm_crnVecGrad hB]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← forall_mul_norm_sq_le_dotProduct_iff_le_minSymmEigenvalue
    (crnVecHess B F X_star) (crnVecHess_isSymm B hF X_star) (-Real.sqrt ε)]
  constructor
  · intro h z
    have hz_mem : B *ᵥ z.ofLp ∈
        {v : Fin n × Fin n → ℝ | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v} := by
      rw [← hB.2]
      exact ⟨z.ofLp, rfl⟩
    obtain ⟨H, hH⟩ := hz_mem
    have hnorm : ‖H‖ = ‖z‖ := hB.norm_sub_eq_norm_of_mulVec hH.symm
    have hquad : z.ofLp ⬝ᵥ (crnVecHess B F X_star *ᵥ z.ofLp) =
        ⟪matHessian F X_star H, H⟫_ℝ := by
      rw [dotProduct_crnVecHess_mulVec hF X_star hH.symm hH.symm, matDirDeriv2_def]
    rw [hquad, ← hnorm]
    exact h H
  · intro h H
    obtain ⟨z, hz, -⟩ := hB.existsUnique_coord H
    let zL : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 z
    have hnorm : ‖H‖ = ‖zL‖ := hB.norm_sub_eq_norm_of_mulVec hz
    have hquad : zL.ofLp ⬝ᵥ (crnVecHess B F X_star *ᵥ zL.ofLp) =
        ⟪matHessian F X_star H, H⟫_ℝ := by
      rw [dotProduct_crnVecHess_mulVec hF X_star hz hz, matDirDeriv2_def]
    rw [hnorm, ← hquad]
    exact h zL

/-- Cubic-regularized subproblem gradient bound: if $F \in C^2(V)$ has $L$-Lipschitz Hessian and
$M > 0$, then at any global minimizer $T$ of `crnModel F M X`,
$\|\nabla F(T)\|_F \leq \frac{1}{2}(M + L)\|T - X\|_F^2$. -/
theorem grad_bdd_of_crnModel_min {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    {F : V → ℝ} {L : ℝ} (hF : ContDiff ℝ 2 F) (hLip : HasLipschitzHessian F L)
    {M : ℝ} (hM : 0 < M) (X : V) {T : V}
    (hmin : IsMinOn (crnModel F M X) Set.univ T) :
    ‖matGrad F T‖ ≤ (1 / 2) * (M + L) * ‖T - X‖ ^ 2 := by
  have h1 := crnModel_firstOrder_opt hF M X hmin
  have heq : matGrad F X + matHessian F X (T - X) = -(((M / 2) * ‖T - X‖) • (T - X)) :=
    eq_neg_of_add_eq_zero_left h1
  have hnorm1 : ‖matGrad F X + matHessian F X (T - X)‖ = (M / 2) * ‖T - X‖ ^ 2 := by
    rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    ring
  have hnorm2 := norm_matGrad_sub_matHessian_le hF hLip X T
  rw [norm_sub_rev X T] at hnorm2
  have hsplit : matGrad F T = (matGrad F T - matGrad F X - matHessian F X (T - X)) +
      (matGrad F X + matHessian F X (T - X)) := by abel
  calc ‖matGrad F T‖
      = ‖(matGrad F T - matGrad F X - matHessian F X (T - X)) +
          (matGrad F X + matHessian F X (T - X))‖ := congrArg norm hsplit
    _ ≤ ‖matGrad F T - matGrad F X - matHessian F X (T - X)‖ +
          ‖matGrad F X + matHessian F X (T - X)‖ := norm_add_le _ _
    _ ≤ (L / 2) * ‖T - X‖ ^ 2 + (M / 2) * ‖T - X‖ ^ 2 := add_le_add hnorm2 hnorm1.le
    _ = (1 / 2) * (M + L) * ‖T - X‖ ^ 2 := by ring

/-- Vectorized second-order potential function:
$\mu_M(X) := \max\left\{\sqrt{\frac{2}{L + M}\|b_X\|_2},\;
\frac{-2}{2 L + M} \lambda_{\min}(A_X)\right\}$. -/
@[expose, nolint defsWithUnderscore]
def crnPotential {n d : ℕ} [NeZero d] {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (L M : ℝ) (X : V) : ℝ :=
  max (Real.sqrt ((2 / (L + M)) * ‖crnVecGrad B F X‖))
    ((-2 / (2 * L + M)) * minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X))

/-- Unfolding identity for `crnPotential`. -/
theorem crnPotential_def {n d : ℕ} [NeZero d] {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (B : Matrix (Fin n × Fin n) (Fin d) ℝ) {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (L M : ℝ) (X : V) :
    crnPotential B hF L M X =
      max (Real.sqrt ((2 / (L + M)) * ‖crnVecGrad B F X‖))
        ((-2 / (2 * L + M)) *
          minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X)) := rfl

/-- Subspace-intrinsic second-order potential (coinciding with `crnPotential` whenever
$V$ is nontrivial):
$\mu_M^{\mathrm{int}}(X) := \max\left\{\sqrt{\frac{2}{L + M}\|\nabla F(X)\|_F},\;
\frac{2}{2 L + M} \sup_{\|H\|_F = 1} \langle -\nabla^2 F(X)[H], H \rangle\right\}$. -/
@[expose, nolint defsWithUnderscore]
def subspacePotential {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L M : ℝ) (X : V) : ℝ :=
  max (Real.sqrt ((2 / (L + M)) * ‖matGrad F X‖))
    ((2 / (2 * L + M)) * sSup {r : ℝ | ∃ H : V, ‖H‖ = 1 ∧ r = -⟪matHessian F X H, H⟫_ℝ})

/-- Unfolding identity for `subspacePotential`. -/
theorem subspacePotential_def {n : ℕ} {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)}
    (F : V → ℝ) (L M : ℝ) (X : V) :
    subspacePotential F L M X =
      max (Real.sqrt ((2 / (L + M)) * ‖matGrad F X‖))
        ((2 / (2 * L + M)) *
          sSup {r : ℝ | ∃ H : V, ‖H‖ = 1 ∧ r = -⟪matHessian F X H, H⟫_ℝ}) := rfl

private lemma sSup_neg_rayleigh_eq_neg_minSymmEigenvalue {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (X : V) :
    sSup {r : ℝ | ∃ H : V, ‖H‖ = 1 ∧ r = -⟪matHessian F X H, H⟫_ℝ} =
      -minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) := by
  let S : Set ℝ := {r : ℝ | ∃ H : V, ‖H‖ = 1 ∧ r = -⟪matHessian F X H, H⟫_ℝ}
  obtain ⟨z, hz1, hz_eq⟩ :=
    exists_unit_dotProduct_mulVec_eq_minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X)
  have hz_mem : B *ᵥ z.ofLp ∈
      {v : Fin n × Fin n → ℝ | ∃ H : V, Matrix.vec (H : Matrix (Fin n) (Fin n) ℝ) = v} := by
    rw [← hB.2]
    exact ⟨z.ofLp, rfl⟩
  obtain ⟨H₀, hH₀⟩ := hz_mem
  have hH₀_norm : ‖H₀‖ = 1 := (hB.norm_sub_eq_norm_of_mulVec hH₀.symm).trans hz1
  have hH₀_val : -⟪matHessian F X H₀, H₀⟫_ℝ =
      -minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) := by
    rw [← matDirDeriv2_def, ← dotProduct_crnVecHess_mulVec hF X hH₀.symm hH₀.symm, hz_eq]
  have hmem : -minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) ∈ S :=
    ⟨H₀, hH₀_norm, hH₀_val.symm⟩
  have hne : S.Nonempty := ⟨_, hmem⟩
  have hub : ∀ r ∈ S, r ≤ -minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) := by
    rintro r ⟨H, hH1, rfl⟩
    obtain ⟨w, hw, -⟩ := hB.existsUnique_coord H
    let wL : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    have hw_norm : ‖wL‖ = 1 := (hB.norm_sub_eq_norm_of_mulVec hw).symm.trans hH1
    have hray := minSymmEigenvalue_mul_norm_sq_le_dotProduct
      (crnVecHess B F X) (crnVecHess_isSymm B hF X) wL
    rw [hw_norm, one_pow, mul_one,
      dotProduct_crnVecHess_mulVec hF X hw hw, matDirDeriv2_def] at hray
    linarith
  exact le_antisymm (csSup_le hne hub) (le_csSup ⟨_, hub⟩ hmem)

/-- On any matrix subspace with `[NeZero d]` and `IsSubspaceVecBasis V B`,
`subspacePotential F L M X = crnPotential B hF L M X`. -/
theorem subspacePotential_eq_crnPotential {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F) (L M : ℝ) (X : V) :
    subspacePotential F L M X = crnPotential B hF L M X := by
  rw [subspacePotential_def, crnPotential_def, norm_crnVecGrad hB,
    sSup_neg_rayleigh_eq_neg_minSymmEigenvalue hB hF X]
  congr 1
  ring

/-- Stationarity criterion from `crnPotential`: if $L > 0$, $M > 0$, $\epsilon > 0$, and
$\mu_M(X) \leq \min\left\{\sqrt{\frac{2\epsilon}{L + M}},\,
\frac{2\sqrt{\epsilon}}{2 L + M}\right\}$, then $X$ is second-order $\epsilon$-stationary. -/
theorem isSecondOrderStationary_of_crnPotential_le {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    {L M ε : ℝ} (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) (X : V)
    (hmu : crnPotential B hF L M X ≤
      min (Real.sqrt (2 * ε / (L + M))) (2 * Real.sqrt ε / (2 * L + M))) :
    IsSecondOrderStationary F ε X := by
  rw [isSecondOrderStationary_iff_vec hB hF]
  refine ⟨hε, ?_, ?_⟩
  · have h1 : Real.sqrt ((2 / (L + M)) * ‖crnVecGrad B F X‖) ≤ Real.sqrt (2 * ε / (L + M)) :=
      ((le_max_left _ _).trans_eq (crnPotential_def B hF L M X).symm).trans
        (hmu.trans (min_le_left _ _))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    have hLM : 0 < 2 / (L + M) := div_pos two_pos (add_pos hL hM)
    rw [Real.sq_sqrt (mul_nonneg hLM.le (norm_nonneg _)),
      Real.sq_sqrt (div_nonneg (mul_nonneg two_pos.le hε.le) (add_pos hL hM).le)] at hsq
    have hsq' : (2 / (L + M)) * ‖crnVecGrad B F X‖ ≤ (2 / (L + M)) * ε := by
      simpa only [div_mul_eq_mul_div] using hsq
    exact le_of_mul_le_mul_left hsq' hLM
  · have h2 : (-2 / (2 * L + M)) * minSymmEigenvalue (crnVecHess B F X)
        (crnVecHess_isSymm B hF X) ≤ 2 * Real.sqrt ε / (2 * L + M) :=
      ((le_max_right _ _).trans_eq (crnPotential_def B hF L M X).symm).trans
        (hmu.trans (min_le_right _ _))
    have hdenom : 0 < 2 * L + M := by linarith
    have h2' := mul_le_mul_of_nonneg_left h2 hdenom.le
    have hmul1 : (2 * L + M) *
        ((-2 / (2 * L + M)) * minSymmEigenvalue (crnVecHess B F X)
          (crnVecHess_isSymm B hF X)) =
        -2 * minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) := by
      field_simp [hdenom.ne']
    have hmul2 : (2 * L + M) * (2 * Real.sqrt ε / (2 * L + M)) = 2 * Real.sqrt ε := by
      field_simp [hdenom.ne']
    rw [hmul1, hmul2] at h2'
    linarith

/-- On any subspace $V$ (including `Subsingleton V` where `d = 0`), if `subspacePotential F L M X`
is bounded by $\min\left\{\sqrt{\frac{2\epsilon}{L+M}}, \frac{2\sqrt{\epsilon}}{2L+M}\right\}$,
then $X$ is second-order $\epsilon$-stationary. -/
theorem isSecondOrderStationary_of_subspacePotential_le {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    {L M ε : ℝ} (hL : 0 < L) (hM : 0 < M) (hε : 0 < ε) (X : V)
    (hmu : subspacePotential F L M X ≤
      min (Real.sqrt (2 * ε / (L + M))) (2 * Real.sqrt ε / (2 * L + M))) :
    IsSecondOrderStationary F ε X := by
  by_cases hd : Module.finrank ℝ V = 0
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    refine ⟨hε, ?_, ?_⟩
    · rw [Subsingleton.elim (matGrad F X) 0, norm_zero]
      exact hε.le
    · intro H
      rw [Subsingleton.elim H 0, Subsingleton.elim (matHessian F X 0) 0, norm_zero,
        inner_zero_left]
      norm_num
  · have : NeZero (Module.finrank ℝ V) := ⟨hd⟩
    rw [subspacePotential_eq_crnPotential (subspaceVecBasis_spec V) hF] at hmu
    exact isSecondOrderStationary_of_crnPotential_le (subspaceVecBasis_spec V) hF hL hM hε X hmu

/-- Counterexample on $\mathcal{S}^{2 \times 2}$ refuting the Appendix C (`arxiv_main.tex:1259`)
printed `max` / `-2ε` potential threshold: for $F(X) = -\frac{3}{8}\|X\|_F^2$, $L = 1$, $M = 1$,
$\epsilon = \frac{1}{4}$, and $X = 0$, $\mu_M(0) = \frac{1}{2}$ satisfies both the printed
$\max\{\sqrt{2\epsilon / (L + M)}, -2\epsilon / (2L + M)\}$ bound and even
$\max\{\sqrt{2\epsilon / (L + M)}, 2\sqrt{\epsilon} / (2L + M)\}$, yet $0$ is not second-order
$\epsilon$-stationary. -/
theorem subspacePotential_printed_max_counterexample :
    let F : symmSubmodule 2 → ℝ := fun X ↦ (-3 / 8 : ℝ) * ‖X‖ ^ 2
    ContDiff ℝ 2 F ∧ HasLipschitzHessian F 1 ∧
      subspacePotential F 1 1 0 ≤
        max (Real.sqrt (2 * (1 / 4) / (1 + 1))) ((-2 * (1 / 4)) / (2 * 1 + 1)) ∧
      subspacePotential F 1 1 0 ≤
        max (Real.sqrt (2 * (1 / 4) / (1 + 1))) (2 * Real.sqrt (1 / 4) / (2 * 1 + 1)) ∧
      ¬ IsSecondOrderStationary F (1 / 4) 0 := by
  intro F
  have hF : ContDiff ℝ 2 F :=
    contDiff_const.mul ((contDiff_id (𝕜 := ℝ) (E := symmSubmodule 2)).norm_sq ℝ)
  have hgrad : ∀ Z : symmSubmodule 2, matGrad F Z = (-3 / 4 : ℝ) • Z := by
    intro Z; rw [matGrad_def]; refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    have hd : HasFDerivAt (fun W : symmSubmodule 2 ↦ ‖W‖ ^ 2)
        ((2 : ℕ) • (innerSL ℝ Z).comp (ContinuousLinearMap.id ℝ (symmSubmodule 2))) Z :=
      (hasFDerivAt_id Z).norm_sq
    refine (hd.const_mul (-3 / 8 : ℝ)).congr_fderiv ?_
    ext U
    simp only [smul_apply, two_smul, add_apply, ContinuousLinearMap.comp_id, smul_eq_mul,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    ring
  have hhess : ∀ Z H : symmSubmodule 2, matHessian F Z H = (-3 / 4 : ℝ) • H := fun Z H ↦ by
    rw [matHessian_def]
    have hfun : (fun t : ℝ ↦ matGrad F (Z + t • H)) =
        fun t : ℝ ↦ (-3 / 4 : ℝ) • Z + t • ((-3 / 4 : ℝ) • H) := by
      funext t; rw [hgrad, smul_add, smul_comm t (-3 / 4 : ℝ) H]
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ (-3 / 4 : ℝ) • Z + t • ((-3 / 4 : ℝ) • H))
        ((-3 / 4 : ℝ) • H) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const ((-3 / 4 : ℝ) • H)).const_add ((-3 / 4 : ℝ) • Z)
    exact hd.deriv
  have hLip : HasLipschitzHessian F 1 := by
    refine ⟨one_pos, fun Z₁ Z₂ ↦ ?_⟩
    have hzero : (fun H₁ H₂ : symmSubmodule 2 ↦ matDirDeriv2 F Z₁ H₁ H₂ - matDirDeriv2 F Z₂ H₁ H₂) =
        fun H₁ H₂ ↦ ⟪(0 : symmSubmodule 2 →L[ℝ] symmSubmodule 2) H₁, H₂⟫_ℝ := by
      ext H₁ H₂
      rw [matDirDeriv2_def, matDirDeriv2_def, hhess, hhess, sub_self, zero_apply, inner_zero_left]
    rw [hzero, bilinSphereNorm_inner_clm, norm_zero, one_mul]
    exact norm_nonneg _
  let H₀ : symmSubmodule 2 := ⟨Matrix.single 0 0 1, mem_symmSubmodule_iff.mpr <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have hH₀_norm : ‖H₀‖ = 1 := by
    have hsq : ‖H₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, submodule_inner_eq_trace, Matrix.trace_fin_two]
      simp [H₀, Matrix.mul_apply, Fin.sum_univ_two]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg H₀])
  have hsSup_eq :
      sSup {r : ℝ | ∃ H : symmSubmodule 2, ‖H‖ = 1 ∧ r = -⟪matHessian F 0 H, H⟫_ℝ} = 3 / 4 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨3 / 4, H₀, hH₀_norm, ?_⟩ ?_
      · rw [hhess, real_inner_smul_left, real_inner_self_eq_norm_sq, hH₀_norm]; norm_num
      · rintro r ⟨H, hH, rfl⟩
        rw [hhess, real_inner_smul_left, real_inner_self_eq_norm_sq, hH]; norm_num
    · refine le_csSup ⟨3 / 4, ?_⟩ ⟨H₀, hH₀_norm, ?_⟩
      · rintro r ⟨H, hH, rfl⟩
        rw [hhess, real_inner_smul_left, real_inner_self_eq_norm_sq, hH]; norm_num
      · rw [hhess, real_inner_smul_left, real_inner_self_eq_norm_sq, hH₀_norm]; norm_num
  have hmu : subspacePotential F 1 1 0 = 1 / 2 := by
    rw [subspacePotential_def, hgrad 0, smul_zero, norm_zero, mul_zero, Real.sqrt_zero, hsSup_eq]
    norm_num
  have hsqrt : Real.sqrt (2 * (1 / 4 : ℝ) / (1 + 1)) = 1 / 2 := by
    rw [show (2 : ℝ) * (1 / 4) / (1 + 1) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨hF, hLip, ?_, ?_, ?_⟩
  · rw [hmu, hsqrt]; exact le_max_left _ _
  · rw [hmu, hsqrt]; exact le_max_left _ _
  · intro hstat
    have h2 := ((isSecondOrderStationary_iff F (1 / 4) 0).mp hstat).2.2 H₀
    rw [hhess, real_inner_smul_left, real_inner_self_eq_norm_sq, hH₀_norm,
      show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
    norm_num at h2

/-- Vectorized potential-function bound: if $F \in C^2(V)$ has $L$-Lipschitz Hessian, $M > 0$,
`z_X` globally minimizes `vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M`, and
$T = X + H_X$ with $\mathrm{vec}(H_X) = B z_X$, then $\mu_M(T) \leq \|z_X\|_2$. -/
theorem potential_func_bdd {n d : ℕ} [NeZero d]
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {B : Matrix (Fin n × Fin n) (Fin d) ℝ}
    (hB : IsSubspaceVecBasis V B) {F : V → ℝ} {L : ℝ} (hF : ContDiff ℝ 2 F)
    (hLip : HasLipschitzHessian F L) {M : ℝ} (hM : 0 < M) (X : V)
    {z_X : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M)
      Set.univ z_X)
    {H_X : V} (hHX : B *ᵥ z_X.ofLp = Matrix.vec (H_X : Matrix (Fin n) (Fin n) ℝ)) :
    crnPotential B hF L M (X + H_X) ≤ ‖z_X‖ := by
  let T : V := X + H_X
  have hT_sub : T - X = H_X := add_sub_cancel_left X H_X
  have hz_sub : B *ᵥ z_X.ofLp = Matrix.vec ((T - X : V) : Matrix (Fin n) (Fin n) ℝ) := by
    rwa [hT_sub]
  have hmin_T : IsMinOn (crnModel F M X) Set.univ T :=
    (isMinOn_crnModel_iff_vec hB hF M X T hz_sub).mpr hmin
  have hnorm_H : ‖H_X‖ = ‖z_X‖ := hB.norm_sub_eq_norm_of_mulVec hHX
  have hgrad_b : ‖crnVecGrad B F T‖ ≤ (1 / 2) * (L + M) * ‖z_X‖ ^ 2 := by
    rw [norm_crnVecGrad hB]
    have hg := grad_bdd_of_crnModel_min hF hLip hM X hmin_T
    rw [hT_sub, hnorm_H] at hg
    linarith
  have hsqrt_le : Real.sqrt ((2 / (L + M)) * ‖crnVecGrad B F T‖) ≤ ‖z_X‖ := by
    have hL := hLip.1
    have hLM : 0 < L + M := add_pos hL hM
    have hmul : (2 / (L + M)) * ‖crnVecGrad B F T‖ ≤ ‖z_X‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hgrad_b (div_pos two_pos hLM).le
      have heq : (2 / (L + M)) * ((1 / 2) * (L + M) * ‖z_X‖ ^ 2) = ‖z_X‖ ^ 2 := by
        field_simp [hLM.ne']
      exact h1.trans_eq heq
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg z_X, hmul⟩
  have h2nd := vecCubicSubproblemObj_secondOrder_opt
    (crnVecGrad B F X) (crnVecHess B F X) (crnVecHess_isSymm B hF X) M hmin
  have h2nd_eig : -((M / 2) * ‖z_X‖) ≤
      minSymmEigenvalue (crnVecHess B F X) (crnVecHess_isSymm B hF X) := by
    rw [← forall_mul_norm_sq_le_dotProduct_iff_le_minSymmEigenvalue]
    intro w
    have hpsd := h2nd.dotProduct_mulVec_nonneg w.ofLp
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul] at hpsd
    have hww : w.ofLp ⬝ᵥ w.ofLp = ‖w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hww] at hpsd
    linarith
  have hlip_op :
      ‖(crnVecHess B F X - crnVecHess B F T).toEuclideanLin.toContinuousLinearMap‖ ≤ L * ‖z_X‖ := by
    have hl := ((hasLipschitzHessian_iff_crnVecHess_lip hB hF L).mp hLip).2 X T
    have hXT : ‖X - T‖ = ‖z_X‖ := by rw [norm_sub_rev, hT_sub, hnorm_H]
    rwa [hXT] at hl
  have heig_T : -((M / 2 + L) * ‖z_X‖) ≤
      minSymmEigenvalue (crnVecHess B F T) (crnVecHess_isSymm B hF T) := by
    have hweyl := minSymmEigenvalue_sub_le_of_norm_sub_le
      (crnVecHess B F T) (crnVecHess B F X)
      (crnVecHess_isSymm B hF T) (crnVecHess_isSymm B hF X) hlip_op
    linarith
  have heig_le : (-2 / (2 * L + M)) *
      minSymmEigenvalue (crnVecHess B F T) (crnVecHess_isSymm B hF T) ≤ ‖z_X‖ := by
    have hL := hLip.1
    have hdenom : 0 < 2 * L + M := by linarith
    have hneg_le : -2 / (2 * L + M) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hdenom.le
    have hmul := mul_le_mul_of_nonpos_left heig_T hneg_le
    have heq : (-2 / (2 * L + M)) * (-((M / 2 + L) * ‖z_X‖)) = ‖z_X‖ := by
      field_simp [hdenom.ne']
      ring
    exact hmul.trans_eq heq
  rw [crnPotential_def]
  exact max_le hsqrt_le heig_le

/-- Subspace-intrinsic potential-function bound, valid for all $V$ including `Subsingleton V`
(`d = 0`): if $F \in C^2(V)$ has $L$-Lipschitz Hessian, $M > 0$, and $T$ globally minimizes
`crnModel F M X`, then `subspacePotential F L M T ≤ ‖T - X‖`. -/
theorem subspacePotential_le_norm_of_crnModel_min {n : ℕ}
    {V : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} {F : V → ℝ} {L : ℝ} (hF : ContDiff ℝ 2 F)
    (hLip : HasLipschitzHessian F L) {M : ℝ} (hM : 0 < M) (X : V) {T : V}
    (hmin : IsMinOn (crnModel F M X) Set.univ T) :
    subspacePotential F L M T ≤ ‖T - X‖ := by
  by_cases hd : Module.finrank ℝ V = 0
  · have hsub : Subsingleton V := Module.finrank_zero_iff.mp hd
    rw [subspacePotential_def, Subsingleton.elim (matGrad F T) 0, norm_zero, mul_zero,
      Real.sqrt_zero]
    have hemp : {r : ℝ | ∃ H : V, ‖H‖ = 1 ∧ r = -⟪matHessian F T H, H⟫_ℝ} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro H hH1 _
      rw [Subsingleton.elim H 0, norm_zero] at hH1
      norm_num at hH1
    rw [hemp, Real.sSup_empty, mul_zero, max_self]
    exact norm_nonneg _
  · have : NeZero (Module.finrank ℝ V) := ⟨hd⟩
    let B := subspaceVecBasis V
    have hB := subspaceVecBasis_spec V
    obtain ⟨z_X, hz_X, -⟩ := hB.existsUnique_coord (T - X)
    let zL : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) := WithLp.toLp 2 z_X
    have hzL : B *ᵥ zL.ofLp = Matrix.vec ((T - X : V) : Matrix (Fin n) (Fin n) ℝ) := hz_X
    have hmin_z : IsMinOn (vecCubicSubproblemObj (crnVecGrad B F X) (crnVecHess B F X) M)
        Set.univ zL := (isMinOn_crnModel_iff_vec hB hF M X T hzL).mp hmin
    have hpot := potential_func_bdd hB hF hLip hM X hmin_z hzL
    have hTX : X + (T - X) = T := add_sub_cancel X T
    have hnorm : ‖T - X‖ = ‖zL‖ := hB.norm_sub_eq_norm_of_mulVec hzL
    rw [hTX] at hpot
    rwa [subspacePotential_eq_crnPotential hB hF, hnorm]

end Papers.arxiv_2209_01229
