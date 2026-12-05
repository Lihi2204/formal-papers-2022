module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Tarek, Yijiang Huang, "Simplifying
   deflation for non-convex optimization with applications in Bayesian inference and topology
   optimization", arXiv:2201.11926 (arXiv:2201.11926v1), https://arxiv.org/abs/2201.11926. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrderNecessity
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2201_11926.BoxOptimality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Box-Constrained Nonlinear Programming Second-Order Optimality

Formalization of the second-order optimality discussion in Section 3.1 of Tarek and Huang
(`arXiv:2201.11926v1`,
`arxiv_version.tex`, lines 168–188), together with two-dimensional
counterexamples to both necessity and sufficiency of the stated normal-space matrix inequality, the
general active-kernel second-order necessary condition, the strict-complementarity second-order
sufficient condition, and a concrete two-dimensional strict local minimizer witness. All
declarations are verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_11926.jacobianTranspose` and
  `Papers.arxiv_2201_11926.HasPaperSecondOrderCondition`: transposed equality-constraint Jacobian
  $\nabla c(x)$ and normal-space matrix inequality
  $\nabla c(x)^T \nabla_{xx}^2 \mathcal{L}(x, \lambda, z_+, z_-) \nabla c(x) \succeq 0$, with
  `jacobianTranspose_def`, `jacobianTranspose_apply`, `hasPaperSecondOrderCondition_def`, and
  `hasPaperSecondOrderCondition_iff`.
- `Papers.arxiv_2201_11926.exists_regular_kkt_paperSecondOrder_not_isLocalMinOn`: regular 2D KKT
  point satisfying strict positive definiteness of
  $\nabla c(x)^T \nabla_{xx}^2 \mathcal{L}(x, \lambda, z_+, z_-) \nabla c(x)$ that fails to be a
  local minimizer.
- `Papers.arxiv_2201_11926.exists_regular_isLocalMinOn_not_paperSecondOrder`: regular 2D strict
  local minimizer satisfying `IsBoxKKTPoint` at which `HasPaperSecondOrderCondition` fails for
  every KKT multiplier triple.
- `Papers.arxiv_2201_11926.box_secondOrder_necessity_of_isLocalMinOn` and
  `Papers.arxiv_2201_11926.box_secondOrder_necessity_of_interior_isLocalMinOn`: active-kernel
  second-order necessary optimality condition for arbitrary regular local minimizers of `boxNLP`
  (with active box bounds included) and its interior specialization.
- `Papers.arxiv_2201_11926.box_strictLocalMinOn_of_ssosc` and
  `Papers.arxiv_2201_11926.exists_boxNLP_strictLocalMin_fin2`: second-order sufficient optimality
  condition under strict complementarity and a concrete 2D strict local minimizer witness.

## Source correspondence

Anchored to `arxiv_version.tex`, Section 3.1
(, lines 168–188):

-  (lines 168–188): `jacobianTranspose`, `HasPaperSecondOrderCondition`,
  `exists_regular_kkt_paperSecondOrder_not_isLocalMinOn`,
  `exists_regular_isLocalMinOn_not_paperSecondOrder`,
  `box_secondOrder_necessity_of_isLocalMinOn`,
  `box_secondOrder_necessity_of_interior_isLocalMinOn`, `box_strictLocalMinOn_of_ssosc`,
  `exists_boxNLP_strictLocalMin_fin2`.

## Formalization Notes

In `arXiv:2201.11926v1` (`arxiv_version.tex`, Section 3.1,
lines 168–188), display  writes the second-order condition as
$\nabla c(x)^T \nabla_{xx}^2 \mathcal{L}(x, \lambda, z_+, z_-) \nabla c(x) \succeq 0$, asserts
that every regular local minimizer satisfies  and
(lines 168–184), and subsequently refers to  and  as
sufficient conditions for optimality (lines 186–187). Contracting the Lagrangian Hessian with
$\nabla c(x)$ tests directions in the normal subspace $\mathrm{range}(\nabla c(x))$ rather than the
critical tangent subspace, so  is neither necessary nor sufficient:

1. **Failure of necessity**: On `EuclideanSpace ℝ (Fin 2)` with $f(x) = x_0^2 - x_1^2$,
   $c(x)_0 = x_1$, and $-1 \le x \le 1$, the point $x = 0$ is feasible, satisfies LICQ, and is a
   strict local minimizer on the feasible set with unique KKT multipliers $(0, 0, 0)$, yet
   $\nabla c(0)^T \nabla_{xx}^2 \mathcal{L}(0, 0, 0, 0) \nabla c(0) = [-2] \not\succeq 0$
   (`exists_regular_isLocalMinOn_not_paperSecondOrder`). The standard second-order necessary
   condition holds instead on the active constraint kernel `(boxNLP f c l u).activeKernel x`
   (`box_secondOrder_necessity_of_isLocalMinOn`).
2. **Failure of sufficiency**: On `EuclideanSpace ℝ (Fin 2)` with $f(x) = -x_0^2 + x_1^2$,
   $c(x)_0 = x_1$, and $-1 \le x \le 1$, the point $x = 0$ satisfies LICQ, `IsBoxKKTPoint` with
   multipliers $(0, 0, 0)$, and strict positive definiteness
   $\nabla c(0)^T \nabla_{xx}^2 \mathcal{L}(0, 0, 0, 0) \nabla c(0) = [2] \succ 0$, yet $x = 0$ is
   not a local minimizer (`exists_regular_kkt_paperSecondOrder_not_isLocalMinOn`). Sufficient
   conditions for a strict local minimizer hold under strict complementarity for active box bounds
   and strict positive definiteness on `activeKernel` (`box_strictLocalMinOn_of_ssosc`).
-/

public section

open Filter Set Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2201_11926

/-! ### 1. Normal-Space Matrix Condition and Two-Dimensional Counterexamples -/

section PaperSecondOrder

/-- Transposed equality-constraint Jacobian matrix $\nabla c(x)$ of size $n \times m$ whose $i$-th
column is the Euclidean gradient $\nabla (y \mapsto c(y)_i)(x)$. -/
noncomputable def jacobianTranspose {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun j i ↦ (∇ (fun y ↦ c y i) x) j

/-- Definitional unfolding of `jacobianTranspose`. -/
theorem jacobianTranspose_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    jacobianTranspose c x = Matrix.of fun j i ↦ (∇ (fun y ↦ c y i) x) j := by rfl

/-- Entrywise evaluation of `jacobianTranspose`. -/
@[simp, grind =] theorem jacobianTranspose_apply {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) (i : Fin m) :
    jacobianTranspose c x j i = (∇ (fun y ↦ c y i) x) j := by rfl

/-- Normal-space matrix positive-semidefiniteness condition
$\nabla c(x)^T \nabla_{xx}^2 \mathcal{L}(x, \lambda, z_+, z_-) \nabla c(x) \succeq 0$ contracting
the Lagrangian Hessian with the equality-constraint Jacobian. -/
def HasPaperSecondOrderCondition {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) : Prop :=
  ((jacobianTranspose c x)ᵀ *
    ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus)) *
    jacobianTranspose c x).PosSemidef

/-- Definitional unfolding of `HasPaperSecondOrderCondition`. -/
theorem hasPaperSecondOrderCondition_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (l u : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (zPlus zMinus : Fin n → ℝ) :
    HasPaperSecondOrderCondition f c l u x lam zPlus zMinus =
      ((jacobianTranspose c x)ᵀ *
        ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus)) *
        jacobianTranspose c x).PosSemidef := by rfl

/-- Logical equivalence unfolding `HasPaperSecondOrderCondition`. -/
@[simp, grind =] theorem hasPaperSecondOrderCondition_iff {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (zPlus zMinus : Fin n → ℝ) :
    HasPaperSecondOrderCondition f c l u x lam zPlus zMinus ↔
      ((jacobianTranspose c x)ᵀ *
        ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus)) *
        jacobianTranspose c x).PosSemidef := Iff.rfl

private abbrev R2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev proj2 (j : Fin 2) : StrongDual ℝ R2 :=
  EuclideanSpace.proj (𝕜 := ℝ) j

private lemma hasFDerivAt_coord2 (j : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ y j) (proj2 j) x :=
  (proj2 j).hasFDerivAt

private lemma hasGradientAt_coord2 (j : Fin 2) (x : R2) :
    HasGradientAt (fun y : R2 ↦ y j) (EuclideanSpace.single j (1 : ℝ)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hasFDerivAt_coord2 j x using 1
  ext v
  simp [proj2, EuclideanSpace.inner_single_left]

private lemma hasFDerivAt_coord2_sq (j : Fin 2) (x : R2) :
    HasFDerivAt (fun y : R2 ↦ (y j) ^ 2) ((2 * x j) • proj2 j) x := by
  simpa [pow_one, mul_comm] using (proj2 j).hasFDerivAt.pow 2

private def quad2 (a b : ℝ) (y : R2) : ℝ := a * (y 0) ^ 2 + b * (y 1) ^ 2

private lemma hasFDerivAt_quad2 (a b : ℝ) (x : R2) :
    HasFDerivAt (quad2 a b) ((2 * a * x 0) • proj2 0 + (2 * b * x 1) • proj2 1) x := by
  have h0 : HasFDerivAt (fun y : R2 ↦ a * (y 0) ^ 2) ((2 * a * x 0) • proj2 0) x := by
    convert (hasFDerivAt_coord2_sq 0 x).const_mul a using 1
    ext v; simp [proj2]; ring
  have h1 : HasFDerivAt (fun y : R2 ↦ b * (y 1) ^ 2) ((2 * b * x 1) • proj2 1) x := by
    convert (hasFDerivAt_coord2_sq 1 x).const_mul b using 1
    ext v; simp [proj2]; ring
  exact h0.fun_add h1

private lemma fderiv_quad2 (a b : ℝ) (x : R2) :
    fderiv ℝ (quad2 a b) x = (2 * a * x 0) • proj2 0 + (2 * b * x 1) • proj2 1 :=
  (hasFDerivAt_quad2 a b x).fderiv

private lemma gradient_quad2 (a b : ℝ) (x : R2) :
    ∇ (quad2 a b) x =
      (2 * a * x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * b * x 1) • EuclideanSpace.single 1 (1 : ℝ) := by
  have h : HasGradientAt (quad2 a b)
      ((2 * a * x 0) • EuclideanSpace.single 0 (1 : ℝ) +
        (2 * b * x 1) • EuclideanSpace.single 1 (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
    convert hasFDerivAt_quad2 a b x using 1
    ext v
    simp [proj2, EuclideanSpace.inner_single_left]
  exact h.gradient

private lemma fderiv_fderiv_quad2 (a b : ℝ) (x : R2) :
    fderiv ℝ (fderiv ℝ (quad2 a b)) x =
      (2 * a) • (proj2 0).smulRight (proj2 0) + (2 * b) • (proj2 1).smulRight (proj2 1) := by
  have hfn : fderiv ℝ (quad2 a b) =
      fun y : R2 ↦ (2 * a * y 0) • proj2 0 + (2 * b * y 1) • proj2 1 :=
    funext (fderiv_quad2 a b)
  rw [hfn]
  have hd0 : HasFDerivAt (fun y : R2 ↦ (2 * a * y 0) • proj2 0)
      ((2 * a) • (proj2 0).smulRight (proj2 0)) x := by
    have hlin : HasFDerivAt (fun y : R2 ↦ (2 * a) * y 0) ((2 * a) • proj2 0) x :=
      (proj2 0).hasFDerivAt.const_mul (2 * a)
    convert hlin.smul_const (proj2 0) using 1
    ext v w; simp; ring
  have hd1 : HasFDerivAt (fun y : R2 ↦ (2 * b * y 1) • proj2 1)
      ((2 * b) • (proj2 1).smulRight (proj2 1)) x := by
    have hlin : HasFDerivAt (fun y : R2 ↦ (2 * b) * y 1) ((2 * b) • proj2 1) x :=
      (proj2 1).hasFDerivAt.const_mul (2 * b)
    convert hlin.smul_const (proj2 1) using 1
    ext v w; simp; ring
  exact (hd0.fun_add hd1).fderiv

private lemma unitBox_hasLICQ_zero (f : R2 → ℝ) :
    (boxNLP f (fun y (_ : Fin 1) ↦ y 1) (fun _ ↦ -1) (fun _ ↦ 1)).HasLICQ 0 := by
  let c : R2 → Fin 1 → ℝ := fun y _ ↦ y 1
  let l : Fin 2 → ℝ := fun _ ↦ -1
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let P := boxNLP f c l u
  have hActive : ∀ j : Fin 2 ⊕ Fin 2, j ∉ P.activeSet 0 := by
    rintro (j | j) hj
    · rw [P.mem_activeSet_iff, boxNLP_ineqCon_inl] at hj
      norm_num [u] at hj
    · rw [P.mem_activeSet_iff, boxNLP_ineqCon_inr] at hj
      norm_num [l] at hj
  rw [P.hasLICQ_iff_forall_sum_eq_zero 0]
  intro μ z hzero hsum
  have hz : z = 0 := funext fun j ↦ hzero j (hActive j)
  have hsum_z : (∑ j : Fin 2 ⊕ Fin 2, z j • fderiv ℝ (P.ineqCon j) 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hz, Pi.zero_apply, zero_smul]
  rw [hsum_z, add_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hsum
  have heq0 : P.eqCon 0 = fun y : R2 ↦ y 1 := funext (boxNLP_eqCon f c l u 0)
  have hc0 : fderiv ℝ (P.eqCon 0) 0 = proj2 1 := by
    rw [heq0]; exact (proj2 1).hasFDerivAt.fderiv
  rw [hc0] at hsum
  have hμ0 : μ 0 = 0 := by
    simpa [proj2] using congr_arg (fun L : StrongDual ℝ R2 ↦ L (EuclideanSpace.single 1 1)) hsum
  exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, hz⟩

private lemma unitBox_jacobianTranspose_zero :
    ∀ j : Fin 2, ∀ i : Fin 1,
      jacobianTranspose (fun y : R2 ↦ fun (_ : Fin 1) ↦ y 1) 0 j i = if j = 1 then 1 else 0 := by
  intro j i
  rw [jacobianTranspose_apply]
  have hgc : ∇ (fun y : R2 ↦ y 1) 0 = EuclideanSpace.single 1 (1 : ℝ) :=
    (hasGradientAt_coord2 1 0).gradient
  rw [hgc]
  fin_cases j <;> simp

private lemma quad2_normalMatrix_entry (a b : ℝ) :
    ((jacobianTranspose (fun y : R2 ↦ fun (_ : Fin 1) ↦ y 1) 0)ᵀ *
      ((boxNLP (quad2 a b) (fun y (_ : Fin 1) ↦ y 1) (fun _ ↦ -1)
        (fun _ ↦ 1)).lagrangianHessianMatrix 0 (-(0 : Fin 1 → ℝ)) (Sum.elim 0 0)) *
      jacobianTranspose (fun y : R2 ↦ fun (_ : Fin 1) ↦ y 1) 0) 0 0 = 2 * b := by
  set P := boxNLP (quad2 a b) (fun y (_ : Fin 1) ↦ y 1) (fun _ ↦ -1) (fun _ ↦ 1)
  have hL_eq : (fun y : R2 ↦ P.lagrangian y (-(0 : Fin 1 → ℝ)) (Sum.elim 0 0)) = quad2 a b := by
    ext y
    rw [P.lagrangian_apply, boxNLP_obj]
    have h1 : (∑ i : Fin 1, (-(0 : Fin 1 → ℝ)) i * P.eqCon i y) = 0 := by simp
    have h2 : (∑ j : Fin 2 ⊕ Fin 2, Sum.elim (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) j *
        P.ineqCon j y) = 0 := by rw [Fintype.sum_sum_type]; simp
    rw [h1, h2, sub_zero, sub_zero]
  have hH : ∀ j k : Fin 2,
      P.lagrangianHessianMatrix 0 (-(0 : Fin 1 → ℝ)) (Sum.elim 0 0) j k =
        if j = 0 ∧ k = 0 then 2 * a else if j = 1 ∧ k = 1 then 2 * b else 0 := by
    intro j k
    rw [P.lagrangianHessianMatrix_apply, P.lagrangianSecondDeriv_apply, hL_eq,
      fderiv_fderiv_quad2]
    fin_cases j <;> fin_cases k <;> simp [proj2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    unitBox_jacobianTranspose_zero, hH]
  norm_num

/-- **Counterexample to sufficiency of `HasPaperSecondOrderCondition`**:
on `EuclideanSpace ℝ (Fin 2)` with $f(x) = -x_0^2 + x_1^2$, $c(x)_0 = x_1$, $l = (-1, -1)$, and
$u = (1, 1)$ at $x = 0$ with multipliers $(\lambda, z_+, z_-) = (0, 0, 0)$:
1. $x = 0$ satisfies LICQ (`HasLICQ`);
2. $(0, 0, 0, 0)$ satisfies `IsBoxKKTPoint`;
3. $\nabla c(0)^T \nabla_{xx}^2 \mathcal{L}(0, 0, 0, 0) \nabla c(0) = [2]$ is strictly positive
   definite (hence `HasPaperSecondOrderCondition` holds);
4. yet $x = 0$ is not a local minimizer on `(boxNLP f c l u).feasibleSet` (decreasing along
   $t \mapsto (t, 0)$). -/
theorem exists_regular_kkt_paperSecondOrder_not_isLocalMinOn :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (l u : Fin 2 → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ) (zPlus zMinus : Fin 2 → ℝ),
      ContDiff ℝ 2 f ∧ (∀ i, ContDiff ℝ 2 (fun y ↦ c y i)) ∧
      (boxNLP f c l u).HasLICQ x ∧
      IsBoxKKTPoint f c l u x lam zPlus zMinus ∧
      ((jacobianTranspose c x)ᵀ *
        ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus)) *
        jacobianTranspose c x).PosDef ∧
      HasPaperSecondOrderCondition f c l u x lam zPlus zMinus ∧
      ¬ IsLocalMinOn f (boxNLP f c l u).feasibleSet x := by
  let f : R2 → ℝ := fun y ↦ -(y 0) ^ 2 + (y 1) ^ 2
  let c : R2 → Fin 1 → ℝ := fun y _ ↦ y 1
  let l : Fin 2 → ℝ := fun _ ↦ -1
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let P := boxNLP f c l u
  have hf_eq : f = quad2 (-1) 1 := by ext y; simp [f, quad2]
  have hf_cd : ContDiff ℝ 2 f :=
    (((proj2 0).contDiff.pow 2).neg).add ((proj2 1).contDiff.pow 2)
  have hc_cd : ∀ i : Fin 1, ContDiff ℝ 2 (fun y ↦ c y i) := fun _ ↦ (proj2 1).contDiff
  have hlicq : P.HasLICQ 0 := unitBox_hasLICQ_zero f
  have hkkt : IsBoxKKTPoint f c l u 0 0 0 0 := by
    rw [isBoxKKTPoint_iff]
    refine ⟨?_, fun _ ↦ rfl, fun j ↦ by norm_num [l, u], fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      by simp, by simp⟩
    have hgrad0 : ∇ f 0 = 0 := by rw [hf_eq, gradient_quad2]; simp
    simp [hgrad0]
  set M : Matrix (Fin 1) (Fin 1) ℝ :=
    (jacobianTranspose c 0)ᵀ *
      (P.lagrangianHessianMatrix 0 (-(0 : Fin 1 → ℝ)) (Sum.elim 0 0)) *
      jacobianTranspose c 0
  have hM00 : M 0 0 = 2 := by
    have h := quad2_normalMatrix_entry (-1) 1
    rw [← hf_eq] at h
    linarith
  have hM_posDef : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · ext i j; fin_cases i; fin_cases j; rfl
    · have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
      have hval : star v ⬝ᵥ (M *ᵥ v) = 2 * (v 0) ^ 2 := by
        simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, star_trivial, hM00]
        ring
      rw [hval]
      positivity
  have hnot_min : ¬ IsLocalMinOn f P.feasibleSet 0 := by
    intro hmin
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    obtain ⟨r, hr, hball⟩ := hmin
    let t : ℝ := min (r / 2) (1 / 2)
    have ht_pos : 0 < t := lt_min (half_pos hr) (by norm_num)
    have ht_lt_r : t < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (by norm_num)
    let y : R2 := WithLp.toLp 2 ![t, 0]
    have hy_feas : y ∈ P.feasibleSet := by
      rw [P.mem_feasibleSet_iff, isFeasible_boxNLP_iff]
      refine ⟨fun _ ↦ rfl, fun j ↦ ?_⟩
      fin_cases j
      · change -1 ≤ t ∧ t ≤ 1; exact ⟨by linarith, ht_le_one⟩
      · change -1 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1; norm_num
    have hy_dist : dist y 0 < r := by
      rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hy0 : y 0 = t := rfl
      have hy1 : y 1 = 0 := rfl
      rw [hy0, hy1, Real.norm_eq_abs, abs_of_pos ht_pos]
      simpa [Real.sqrt_sq ht_pos.le] using ht_lt_r
    have hle : f 0 ≤ f y := hball hy_dist hy_feas
    have hf0 : f 0 = 0 := by simp [f]
    have hfy : f y = -(t ^ 2) := by
      change -(y 0) ^ 2 + (y 1) ^ 2 = -(t ^ 2)
      have hy0 : y 0 = t := rfl
      have hy1 : y 1 = 0 := rfl
      rw [hy0, hy1]; ring
    nlinarith [sq_pos_of_pos ht_pos]
  exact ⟨f, c, l, u, 0, 0, 0, 0, hf_cd, hc_cd, hlicq, hkkt, hM_posDef, hM_posDef.posSemidef,
    hnot_min⟩

/-- **Counterexample to necessity of `HasPaperSecondOrderCondition`**:
on `EuclideanSpace ℝ (Fin 2)` with $f(x) = x_0^2 - x_1^2$, $c(x)_0 = x_1$, $l = (-1, -1)$, and
$u = (1, 1)$ at $x = 0$:
1. $x = 0$ is feasible and satisfies LICQ (`HasLICQ`);
2. $x = 0$ is a strict local minimizer of $f$ on `(boxNLP f c l u).feasibleSet`;
3. $x = 0$ admits KKT multipliers satisfying `IsBoxKKTPoint`;
4. for *every* multiplier triple $(\lambda, z_+, z_-)$ satisfying `IsBoxKKTPoint`, the matrix
   $\nabla c(0)^T \nabla_{xx}^2 \mathcal{L}(0, \lambda, z_+, z_-) \nabla c(0) = [-2]$ fails to be
   positive semidefinite, refuting `HasPaperSecondOrderCondition`. -/
theorem exists_regular_isLocalMinOn_not_paperSecondOrder :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (l u : Fin 2 → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ 2 f ∧ (∀ i, ContDiff ℝ 2 (fun y ↦ c y i)) ∧
      (boxNLP f c l u).IsFeasible x ∧
      (boxNLP f c l u).HasLICQ x ∧
      Optimization.IsStrictLocalMinOn f (boxNLP f c l u).feasibleSet x ∧
      (∃ lam zPlus zMinus, IsBoxKKTPoint f c l u x lam zPlus zMinus) ∧
      ∀ lam zPlus zMinus, IsBoxKKTPoint f c l u x lam zPlus zMinus →
        ¬ HasPaperSecondOrderCondition f c l u x lam zPlus zMinus := by
  let f : R2 → ℝ := fun y ↦ (y 0) ^ 2 - (y 1) ^ 2
  let c : R2 → Fin 1 → ℝ := fun y _ ↦ y 1
  let l : Fin 2 → ℝ := fun _ ↦ -1
  let u : Fin 2 → ℝ := fun _ ↦ 1
  let P := boxNLP f c l u
  have hf_eq : f = quad2 1 (-1) := by ext y; simp [f, quad2]; ring
  have hf_cd : ContDiff ℝ 2 f :=
    ((proj2 0).contDiff.pow 2).sub ((proj2 1).contDiff.pow 2)
  have hc_cd : ∀ i : Fin 1, ContDiff ℝ 2 (fun y ↦ c y i) := fun _ ↦ (proj2 1).contDiff
  have hfeas : P.IsFeasible 0 := by
    rw [isFeasible_boxNLP_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ by norm_num [l, u]⟩
  have hlicq : P.HasLICQ 0 := unitBox_hasLICQ_zero f
  have hstrictMin : Optimization.IsStrictLocalMinOn f P.feasibleSet 0 := by
    rw [Optimization.isStrictLocalMinOn_iff]
    refine ⟨P.mem_feasibleSet_iff.2 hfeas, Filter.Eventually.of_forall fun y hy hy_ne ↦ ?_⟩
    have hy1 : y 1 = 0 := ((isFeasible_boxNLP_iff f c l u y).1 (P.mem_feasibleSet_iff.1 hy)).1 0
    have hy0 : y 0 ≠ 0 := fun hy0 ↦ hy_ne (by
      ext k
      fin_cases k
      · exact hy0
      · exact hy1)
    have hf0 : f 0 = 0 := by simp [f]
    have hfy : f y = (y 0) ^ 2 := by simp [f, hy1]
    rw [hf0, hfy]
    positivity
  have hkkt0 : IsBoxKKTPoint f c l u 0 0 0 0 := by
    rw [isBoxKKTPoint_iff]
    refine ⟨?_, fun _ ↦ rfl, fun _ ↦ by norm_num [l, u], fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      by simp, by simp⟩
    have hgrad0 : ∇ f 0 = 0 := by rw [hf_eq, gradient_quad2]; simp
    simp [hgrad0]
  refine ⟨f, c, l, u, 0, hf_cd, hc_cd, hfeas, hlicq, hstrictMin, ⟨0, 0, 0, hkkt0⟩, ?_⟩
  intro lam zPlus zMinus hkkt hpsd
  have h1 := (isBoxKKTPoint_iff_isKKTPoint f c l u 0 lam zPlus zMinus).1 hkkt
  have h0 := (isBoxKKTPoint_iff_isKKTPoint f c l u 0 0 0 0).1 hkkt0
  obtain ⟨hμ, hz⟩ := h1.unique_multipliers_of_hasLICQ hlicq h0
  rw [hasPaperSecondOrderCondition_iff, hμ, hz] at hpsd
  set M : Matrix (Fin 1) (Fin 1) ℝ :=
    (jacobianTranspose c 0)ᵀ *
      (P.lagrangianHessianMatrix 0 (-(0 : Fin 1 → ℝ)) (Sum.elim 0 0)) *
      jacobianTranspose c 0
  have hM00 : M 0 0 = -2 := by
    have h := quad2_normalMatrix_entry 1 (-1)
    rw [← hf_eq] at h
    linarith
  have hnonneg : 0 ≤ star (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) :=
    hpsd.dotProduct_mulVec_nonneg (fun _ ↦ 1)
  have hval : star (fun _ : Fin 1 ↦ (1 : ℝ)) ⬝ᵥ (M *ᵥ fun _ : Fin 1 ↦ (1 : ℝ)) = -2 := by
    simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, star_trivial, hM00]
    ring
  linarith

end PaperSecondOrder

/-! ### 2. Repaired Second-Order Necessity, Sufficiency, and 2D Witness -/

section RepairedSecondOrder

/-- **Second-order KKT necessity for regular local minimizers of `boxNLP`**:
for any local minimizer `x` of `f` on `(boxNLP f c l u).feasibleSet` (allowing arbitrary active
upper or lower box bounds at `x`), if `f` and each `y ↦ c y i` are $C^2$ at `x`, LICQ holds at
`x`, and `(lam, zPlus, zMinus)` satisfies `IsBoxKKTPoint`, then the Lagrangian Hessian is positive
semidefinite on the active constraint kernel `(boxNLP f c l u).activeKernel x`. -/
theorem box_secondOrder_necessity_of_isLocalMinOn {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    {zPlus zMinus : Fin n → ℝ}
    (hmin : IsLocalMinOn f (boxNLP f c l u).feasibleSet x)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ i, ContDiffAt ℝ 2 (fun y ↦ c y i) x)
    (hlicq : (boxNLP f c l u).HasLICQ x)
    (hkkt : IsBoxKKTPoint f c l u x lam zPlus zMinus)
    {d : Fin n → ℝ} (hd : WithLp.toLp 2 d ∈ (boxNLP f c l u).activeKernel x) :
    0 ≤ d ⬝ᵥ ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus) *ᵥ d) := by
  classical
  let P := boxNLP f c l u
  let z : Fin n ⊕ Fin n → ℝ := Sum.elim zPlus zMinus
  have hkktP : P.IsKKTPoint x (-lam) z :=
    (isBoxKKTPoint_iff_isKKTPoint f c l u x lam zPlus zMinus).1 hkkt
  have hx : P.IsFeasible x := ((P.isKKTPoint_iff x (-lam) z).1 hkktP).1
  let Act := {j : Fin n ⊕ Fin n // P.ineqCon j x = 0}
  let Pact : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m ⊕ Act) Empty :=
    ⟨P.obj, Sum.elim P.eqCon (fun j : Act ↦ P.ineqCon j.1), isEmptyElim⟩
  let μAct : Fin m ⊕ Act → ℝ := Sum.elim (-lam) (fun j : Act ↦ z j.1)
  have hinact_open : ∀ᶠ y in 𝓝 x, ∀ k : Fin n ⊕ Fin n, P.ineqCon k x ≠ 0 → 0 ≤ P.ineqCon k y := by
    refine Filter.eventually_all.2 fun k ↦ ?_
    by_cases hk : P.ineqCon k x = 0
    · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hk hne
    · have hk_not : k ∉ P.activeSet x := by rwa [P.mem_activeSet_iff]
      have hpos : 0 < P.ineqCon k x := hx.ineqCon_pos_of_not_mem_activeSet hk_not
      exact ((contDiffAt_boxNLP_ineqCon (k := 1) f c l u k x).continuousAt.eventually
        (Ioi_mem_nhds hpos)).mono fun _ hy _ ↦ hy.le
  have hmin_act : IsLocalMinOn Pact.obj Pact.feasibleSet x := by
    have hpobj : Pact.obj = f := boxNLP_obj f c l u
    rw [hpobj]
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin ⊢
    filter_upwards [hmin, hinact_open] with y hymin hyinact hy_act
    have hy_eq := ((Pact.isFeasible_iff y).1 (Pact.mem_feasibleSet_iff.1 hy_act)).1
    refine hymin (P.mem_feasibleSet_iff.2 ((P.isFeasible_iff y).2 ⟨fun i ↦ hy_eq (Sum.inl i), ?_⟩))
    intro k
    by_cases hk : P.ineqCon k x = 0
    · exact le_of_eq (hy_eq (Sum.inr ⟨k, hk⟩)).symm
    · exact hyinact k hk
  have hlicq_act : Pact.HasLICQ x := by
    rw [Pact.hasLICQ_iff]
    have hlicq' := (P.hasLICQ_iff x).1 hlicq
    let emb : (Fin m ⊕ Act) ⊕ {j : Empty // Pact.ineqCon j x = 0} → Fin m ⊕ Act :=
      Sum.elim id (fun j ↦ isEmptyElim j.1)
    have hemb_inj : Function.Injective emb := by
      rintro (a | ⟨j, _⟩) (b | ⟨k, _⟩) h
      · exact congrArg Sum.inl h
      · exact isEmptyElim k
      · exact isEmptyElim j
      · exact isEmptyElim j
    convert hlicq'.comp emb hemb_inj using 1
    funext w
    rcases w with ((i | j) | ⟨e, _⟩)
    · rfl
    · rfl
    · exact isEmptyElim e
  have hL_same : ∀ y : EuclideanSpace ℝ (Fin n),
      P.lagrangian y (-lam) z = Pact.lagrangian y μAct isEmptyElim := by
    intro y
    rw [P.lagrangian_apply, Pact.lagrangian_apply]
    have hpobj : Pact.obj = P.obj := rfl
    have hempty : (∑ e : Empty, (isEmptyElim e : ℝ) * Pact.ineqCon e y) = 0 := by simp
    have hsum_act : (∑ j : Act, z j.1 * P.ineqCon j.1 y) =
        ∑ k : Fin n ⊕ Fin n, z k * P.ineqCon k y := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ P.ineqCon k x = 0)]
      have hzero : ∑ k ∈ Finset.univ.filter (fun k ↦ ¬ P.ineqCon k x = 0),
          z k * P.ineqCon k y = 0 :=
        Finset.sum_eq_zero fun k hk ↦ by
          have hk' : k ∉ P.activeSet x := by
            rw [P.mem_activeSet_iff]; exact (Finset.mem_filter.1 hk).2
          rw [hkktP.lam_eq_zero_of_not_mem_activeSet hk', zero_mul]
      rw [hzero, add_zero]
      exact (Finset.sum_subtype (Finset.univ.filter (fun k ↦ P.ineqCon k x = 0))
        (fun _ ↦ by simp) (fun k ↦ z k * P.ineqCon k y)).symm
    have hrhs : (∑ w : Fin m ⊕ Act, μAct w * Pact.eqCon w y) =
        (∑ i : Fin m, (-lam) i * P.eqCon i y) + (∑ j : Act, z j.1 * P.ineqCon j.1 y) :=
      Fintype.sum_sum_type _
    rw [hpobj, hempty, sub_zero, hrhs, hsum_act]
    ring
  have hf_P : ContDiffAt ℝ 2 P.obj x := by rwa [boxNLP_obj]
  have hc_P : ∀ i : Fin m, ContDiffAt ℝ 2 (P.eqCon i) x := fun i ↦ by
    rw [show P.eqCon i = fun y ↦ c y i from funext (boxNLP_eqCon f c l u i)]
    exact hc i
  have hf_act : ContDiffAt ℝ 2 Pact.obj x := hf_P
  have hEq_act : ∀ w : Fin m ⊕ Act, ContDiffAt ℝ 2 (Pact.eqCon w) x := by
    rintro (i | j)
    · exact hc_P i
    · exact contDiffAt_boxNLP_ineqCon f c l u j.1 x
  have hkkt_act : Pact.IsKKTPoint x μAct isEmptyElim := by
    rw [Pact.isKKTPoint_iff_fderiv_lagrangian μAct isEmptyElim
      (hf_act.differentiableAt (by norm_num))
      (fun w ↦ (hEq_act w).differentiableAt (by norm_num)) isEmptyElim]
    have hstatP : fderiv ℝ (fun y ↦ P.lagrangian y (-lam) z) x = 0 :=
      ((P.isKKTPoint_iff_fderiv_lagrangian (-lam) z
        (hf_P.differentiableAt (by norm_num))
        (fun i ↦ (hc_P i).differentiableAt (by norm_num))
        (fun k ↦ (contDiffAt_boxNLP_ineqCon (k := 1) f c l u k x).differentiableAt
          one_ne_zero)).1 hkktP).2.2.2
    have hfeas_act : Pact.IsFeasible x := by
      rw [Pact.isFeasible_iff]
      refine ⟨?_, isEmptyElim⟩
      rintro (i | j)
      · exact ((P.isFeasible_iff x).1 hx).1 i
      · exact j.2
    refine ⟨hfeas_act, isEmptyElim, isEmptyElim, ?_⟩
    rwa [← funext hL_same]
  have hd_act : WithLp.toLp 2 d ∈ Pact.activeKernel x := by
    obtain ⟨hd_eq, hd_ineq⟩ := (P.mem_activeKernel_iff).1 hd
    rw [Pact.mem_activeKernel_iff]
    refine ⟨?_, fun e _ ↦ isEmptyElim e⟩
    rintro (i | j)
    · exact hd_eq i
    · exact hd_ineq j.1 (P.mem_activeSet_iff.2 j.2)
  have hnonneg := Pact.lagrangianSecondDeriv_nonneg_of_isLocalMinOn_hasLICQ hmin_act hf_act
    hEq_act hlicq_act hkkt_act hd_act
  have h2_eq : P.lagrangianSecondDeriv x (-lam) z =
      Pact.lagrangianSecondDeriv x μAct isEmptyElim := by
    rw [P.lagrangianSecondDeriv_def, Pact.lagrangianSecondDeriv_def, funext hL_same]
  rw [← P.lagrangianSecondDeriv_eq_dotProduct_mulVec x (WithLp.toLp 2 d) (WithLp.toLp 2 d)
    (-lam) z, h2_eq]
  exact hnonneg

/-- **Interior specialization of second-order KKT necessity for `boxNLP`**:
when a regular local minimizer `x` lies strictly inside the box (`∀ j, l j < x j ∧ x j < u j`),
no box bounds are active and the Lagrangian Hessian is positive semidefinite on the equality
tangent kernel `{d | ∀ i, ⟪∇ (y ↦ c y i) x, d⟫_ℝ = 0}`. -/
theorem box_secondOrder_necessity_of_interior_isLocalMinOn {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    {zPlus zMinus : Fin n → ℝ}
    (hmin : IsLocalMinOn f (boxNLP f c l u).feasibleSet x)
    (hint : ∀ j, l j < x j ∧ x j < u j)
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ i, ContDiffAt ℝ 2 (fun y ↦ c y i) x)
    (hlicq : (boxNLP f c l u).HasLICQ x)
    (hkkt : IsBoxKKTPoint f c l u x lam zPlus zMinus)
    {d : Fin n → ℝ} (hd : ∀ i, ⟪∇ (fun y ↦ c y i) x, WithLp.toLp 2 d⟫_ℝ = 0) :
    0 ≤ d ⬝ᵥ ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus) *ᵥ d) := by
  refine box_secondOrder_necessity_of_isLocalMinOn f c l u hmin hf hc hlicq hkkt ?_
  rw [(boxNLP f c l u).mem_activeKernel_iff_gradient]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [show (boxNLP f c l u).eqCon i = fun y ↦ c y i from funext (boxNLP_eqCon f c l u i)]
    exact hd i
  · rintro (j | j) hj
    · rw [(boxNLP f c l u).mem_activeSet_iff, boxNLP_ineqCon_inl] at hj
      linarith [(hint j).2]
    · rw [(boxNLP f c l u).mem_activeSet_iff, boxNLP_ineqCon_inr] at hj
      linarith [(hint j).1]

/-- **Second-order KKT sufficiency for `boxNLP` (SSOSC + strict complementarity)**:
at a $C^2$ `IsBoxKKTPoint` satisfying strict complementarity for active box bounds and positive
definiteness of the Lagrangian Hessian on `(boxNLP f c l u).activeKernel x`, `x` is a strict local
minimizer of `f` on `(boxNLP f c l u).feasibleSet`. -/
theorem box_strictLocalMinOn_of_ssosc {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (c : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (l u : Fin n → ℝ) {x : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    {zPlus zMinus : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hc : ∀ i, ContDiffAt ℝ 2 (fun y ↦ c y i) x)
    (hkkt : IsBoxKKTPoint f c l u x lam zPlus zMinus)
    (hstrictUpper : ∀ j, x j = u j → 0 < zPlus j)
    (hstrictLower : ∀ j, x j = l j → 0 < zMinus j)
    (hpd : ∀ p : Fin n → ℝ, WithLp.toLp 2 p ∈ (boxNLP f c l u).activeKernel x → p ≠ 0 →
      0 < p ⬝ᵥ ((boxNLP f c l u).lagrangianHessianMatrix x (-lam) (Sum.elim zPlus zMinus) *ᵥ p)) :
    Optimization.IsStrictLocalMinOn f (boxNLP f c l u).feasibleSet x := by
  have hkkt' := (isBoxKKTPoint_iff_isKKTPoint f c l u x lam zPlus zMinus).1 hkkt
  have hstrict : (boxNLP f c l u).HasStrictComplementarity x (Sum.elim zPlus zMinus) := by
    rw [(boxNLP f c l u).hasStrictComplementarity_iff_ineqCon]
    rintro (j | j) hj
    · rw [boxNLP_ineqCon_inl] at hj
      exact hstrictUpper j (sub_eq_zero.1 hj).symm
    · rw [boxNLP_ineqCon_inr] at hj
      exact hstrictLower j (sub_eq_zero.1 hj)
  have hf' : ContDiffAt ℝ 2 (boxNLP f c l u).obj x := by rwa [boxNLP_obj]
  have hc' : ∀ i, ContDiffAt ℝ 2 ((boxNLP f c l u).eqCon i) x := fun i ↦ by
    rw [show (boxNLP f c l u).eqCon i = fun y ↦ c y i from funext (boxNLP_eqCon f c l u i)]
    exact hc i
  have hmin := (boxNLP f c l u).isStrictLocalMinOn_of_ssosc_matrix hf' hc'
    (fun j ↦ contDiffAt_boxNLP_ineqCon f c l u j x) hkkt' hstrict hpd
  rwa [boxNLP_obj] at hmin

private lemma fderiv_sum_sub_one (x : R2) :
    fderiv ℝ (fun y : R2 ↦ y 0 + y 1 - 1) x = proj2 0 + proj2 1 :=
  (((proj2 0).hasFDerivAt.fun_add (proj2 1).hasFDerivAt).sub_const 1).fderiv

private lemma gradient_sum_sub_one (x : R2) :
    ∇ (fun y : R2 ↦ y 0 + y 1 - 1) x =
      EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) := by
  have h : HasGradientAt (fun y : R2 ↦ y 0 + y 1 - 1)
      (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add]
    convert ((hasFDerivAt_coord2 0 x).fun_add (hasFDerivAt_coord2 1 x)).sub_const (1 : ℝ) using 1
    ext v
    simp [proj2, EuclideanSpace.inner_single_left]
  exact h.gradient

/-- **Concrete non-degenerate 2D strict local minimizer witness**:
for $f(x) = x_0^2 + x_1^2$, $c(x)_0 = x_0 + x_1 - 1$, $l = (0, 0)$, and $u = (2, 2)$ at
$x^* = (1/2, 1/2)$ with $\lambda_0 = -1$ and $z_+ = z_- = 0$, the point $x^*$ satisfies LICQ,
`IsBoxKKTPoint`, strict complementarity, and SSOSC on `activeKernel`, hence is a strict local
minimizer on `(boxNLP f c l u).feasibleSet`. -/
theorem exists_boxNLP_strictLocalMin_fin2 :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (c : EuclideanSpace ℝ (Fin 2) → Fin 1 → ℝ) (l u : Fin 2 → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)) (lam : Fin 1 → ℝ) (zPlus zMinus : Fin 2 → ℝ),
      ContDiff ℝ 2 f ∧ (∀ i, ContDiff ℝ 2 (fun y ↦ c y i)) ∧
      (boxNLP f c l u).HasLICQ x ∧
      IsBoxKKTPoint f c l u x lam zPlus zMinus ∧
      Optimization.IsStrictLocalMinOn f (boxNLP f c l u).feasibleSet x := by
  let f : R2 → ℝ := fun y ↦ (y 0) ^ 2 + (y 1) ^ 2
  let c : R2 → Fin 1 → ℝ := fun y _ ↦ y 0 + y 1 - 1
  let l : Fin 2 → ℝ := fun _ ↦ 0
  let u : Fin 2 → ℝ := fun _ ↦ 2
  let x : R2 := WithLp.toLp 2 ![1 / 2, 1 / 2]
  let lam : Fin 1 → ℝ := fun _ ↦ -1
  let P := boxNLP f c l u
  have hx0 : x 0 = 1 / 2 := rfl
  have hx1 : x 1 = 1 / 2 := rfl
  have hf_eq : f = quad2 1 1 := by ext y; simp [f, quad2]
  have hf_cd : ContDiff ℝ 2 f :=
    ((proj2 0).contDiff.pow 2).add ((proj2 1).contDiff.pow 2)
  have hc_cd : ∀ i : Fin 1, ContDiff ℝ 2 (fun y ↦ c y i) := fun _ ↦
    ((proj2 0).contDiff.add (proj2 1).contDiff).sub contDiff_const
  have heq0 : P.eqCon 0 = fun z : R2 ↦ z 0 + z 1 - 1 := funext (boxNLP_eqCon f c l u 0)
  have hint : ∀ j : Fin 2, l j < x j ∧ x j < u j := fun j ↦ by
    fin_cases j
    · change 0 < x 0 ∧ x 0 < 2; rw [hx0]; norm_num
    · change 0 < x 1 ∧ x 1 < 2; rw [hx1]; norm_num
  have hActive : ∀ j : Fin 2 ⊕ Fin 2, j ∉ P.activeSet x := by
    rintro (j | j) hj
    · rw [P.mem_activeSet_iff, boxNLP_ineqCon_inl] at hj
      linarith [(hint j).2]
    · rw [P.mem_activeSet_iff, boxNLP_ineqCon_inr] at hj
      linarith [(hint j).1]
  have hlicq : P.HasLICQ x := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x]
    intro μ z hzero hsum
    have hz : z = 0 := funext fun j ↦ hzero j (hActive j)
    have hsum_z : (∑ j : Fin 2 ⊕ Fin 2, z j • fderiv ℝ (P.ineqCon j) x) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hz, Pi.zero_apply, zero_smul]
    rw [hsum_z, add_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      heq0, fderiv_sum_sub_one] at hsum
    have hμ0 : μ 0 = 0 := by
      simpa [proj2, Pi.single_apply] using
        congr_arg (fun L : StrongDual ℝ R2 ↦ L (EuclideanSpace.single 0 1)) hsum
    exact ⟨funext fun i ↦ by fin_cases i; exact hμ0, hz⟩
  have hkkt : IsBoxKKTPoint f c l u x lam 0 0 := by
    rw [isBoxKKTPoint_iff]
    refine ⟨?_, fun _ ↦ by change x 0 + x 1 - 1 = 0; rw [hx0, hx1]; norm_num,
      fun j ↦ ⟨(hint j).1.le, (hint j).2.le⟩, fun _ ↦ le_rfl, fun _ ↦ le_rfl, by simp, by simp⟩
    rw [hf_eq, gradient_quad2, hx0, hx1, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hgc : ∇ (fun y ↦ c y 0) x =
        EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ) :=
      gradient_sum_sub_one x
    rw [hgc]
    ext k
    fin_cases k <;> simp [lam]
  have hL_fderiv : (fun y : R2 ↦ fderiv ℝ (fun z ↦ P.lagrangian z (-lam) (Sum.elim 0 0)) y) =
      fun y : R2 ↦ fderiv ℝ (quad2 1 1) y - (proj2 0 + proj2 1) := by
    ext y v
    have hf_diff : DifferentiableAt ℝ P.obj y := by
      rw [boxNLP_obj]; exact hf_cd.differentiable (by norm_num) y
    have hc_diff : ∀ i : Fin 1, DifferentiableAt ℝ (P.eqCon i) y := fun i ↦ by
      rw [show P.eqCon i = fun z ↦ c z i from funext (boxNLP_eqCon f c l u i)]
      exact (hc_cd i).differentiable (by norm_num) y
    rw [P.fderiv_lagrangian (-lam) (Sum.elim 0 0) hf_diff hc_diff
      (fun j ↦ (contDiffAt_boxNLP_ineqCon (k := 1) f c l u j y).differentiableAt one_ne_zero)]
    have h1 : (∑ j : Fin 2 ⊕ Fin 2, Sum.elim (0 : Fin 2 → ℝ) (0 : Fin 2 → ℝ) j •
        fderiv ℝ (P.ineqCon j) y) = 0 := by rw [Fintype.sum_sum_type]; simp
    rw [h1, sub_zero, boxNLP_obj, hf_eq, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, heq0, fderiv_sum_sub_one]
    simp [lam]
  have hL2 : P.lagrangianSecondDeriv x (-lam) (Sum.elim 0 0) =
      (2 : ℝ) • (proj2 0).smulRight (proj2 0) + (2 : ℝ) • (proj2 1).smulRight (proj2 1) := by
    rw [P.lagrangianSecondDeriv_def, hL_fderiv, fderiv_sub_const, fderiv_fderiv_quad2]
    norm_num
  have hpd : ∀ p : Fin 2 → ℝ, WithLp.toLp 2 p ∈ P.activeKernel x → p ≠ 0 →
      0 < p ⬝ᵥ (P.lagrangianHessianMatrix x (-lam) (Sum.elim 0 0) *ᵥ p) := by
    intro p _ hp
    rw [← P.lagrangianSecondDeriv_eq_dotProduct_mulVec x (WithLp.toLp 2 p) (WithLp.toLp 2 p), hL2]
    have hval : ((2 : ℝ) • (proj2 0).smulRight (proj2 0) +
        (2 : ℝ) • (proj2 1).smulRight (proj2 1)) (WithLp.toLp 2 p) (WithLp.toLp 2 p) =
        2 * (p 0) ^ 2 + 2 * (p 1) ^ 2 := by simp [proj2]; ring
    rw [hval]
    by_contra hle; push Not at hle
    have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    exact hp (funext fun k ↦ by fin_cases k <;> [exact hp0; exact hp1])
  have hstrictMin : Optimization.IsStrictLocalMinOn f P.feasibleSet x :=
    box_strictLocalMinOn_of_ssosc f c l u hf_cd.contDiffAt (fun i ↦ (hc_cd i).contDiffAt) hkkt
      (fun j hj ↦ absurd hj (hint j).2.ne) (fun j hj ↦ absurd hj (hint j).1.ne') hpd
  exact ⟨f, c, l, u, x, lam, 0, 0, hf_cd, hc_cd, hlicq, hkkt, hstrictMin⟩

end RepairedSecondOrder

end Papers.arxiv_2201_11926
