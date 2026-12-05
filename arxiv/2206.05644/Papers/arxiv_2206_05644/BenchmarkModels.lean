module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ildebrando Magnani, "Monte Carlo with Soft
   Constraints: the Surface Augmented Sampler", arXiv:2206.05644 (v1),
   https://arxiv.org/abs/2206.05644. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2206_05644.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Benchmark Models, Quadratic Taylor Expansion, and Autocorrelation Identity

Formalization of the local quadratic Taylor approximation (Equation (1.3)), the geometric
constraint surface models from Section 4 (Experiments), and the integrated autocorrelation
time decomposition (Equation (4.4)) for Ildebrando Magnani's *Surface Augmented Sampler*
(`arXiv:2206.05644v1`):

1. **Quadratic Taylor expansion**: local quadratic approximation
   $U(x) - (x - x_s)^T \nabla q(x_s) \nabla q(x_s)^T (x - x_s) = o(\|x - x_s\|^2)$ around
   $x_s \in S$ (Equation (1.3)).
2. **Two-Spheres model**: constraint function $q(x) = (|x - c_1|^2 - r_1^2, |x - c_2|^2 - r_2^2)$,
   transposed Jacobian $\nabla q(x)$, characterization of the benchmark intersection circle in
   $\mathbb{R}^3$, constancy $\det(\nabla q(x)^T \nabla q(x)) = 48$, and full-rank positive
   definiteness of $\nabla q(x)^T \nabla q(x)$ along the surface.
3. **Ellipsoid-Sphere model**: sphere-ellipsoid constraint function, transposed Jacobian
   $\nabla q(x)$, explicit $2 \times 2$ Gram determinant formula, proof that the paper's specific
   benchmark axis choice $s = (2, 3, 5)$ produces an empty intersection, and non-constancy of
   $\det(\nabla q(x)^T \nabla q(x))$ on non-empty sphere-ellipsoid intersections.
4. **Integrated autocorrelation time**: symmetric lag-sum decomposition
   $\tau = \sum_{t \in \mathbb{Z}} C_t / C_0 = 1 + (2 / C_0) \sum_{n=0}^\infty C_{n+1}$ for an
   even summable autocovariance sequence (Equation (4.4)).

## Main declarations

* `Papers.arxiv_2206_05644.fderiv_apply_eq_jacobianTranspose_transpose_mulVec`,
  `norm_sq_fderiv_eq_quadratic`, `softPotential_isLittleO_quadratic`: directional derivative
  representation and quadratic Taylor approximation of $U(x)$ near $x_s \in S$ (Equation (1.3)).
* `Papers.arxiv_2206_05644.twoSpheresConstraint`,
  `jacobianTranspose_twoSpheresConstraint`, `mem_twoSpheresBenchmark_iff`,
  `twoSpheres_refPoint_mem`, `twoSpheresBenchmark_gram_det_eq`,
  `twoSpheresBenchmark_gram_posDef`, `twoSpheresBenchmark_gram_det_pos`: Two-Spheres constraint,
  Jacobian, circle characterization, constant Gram determinant $48$, and full-rank positivity.
* `Papers.arxiv_2206_05644.ellipsoidSphereConstraint`,
  `jacobianTranspose_ellipsoidSphereConstraint`, `ellipsoidSphere_gram_det_eq`,
  `constraintSurface_ellipsoidSphereBenchmark_eq_empty`, `ellipsoidSphere_gram_det_nonconst`:
  Ellipsoid-Sphere constraint, Jacobian, Gram determinant, emptiness for $s = (2, 3, 5)$, and
  non-constancy on non-empty intersections.
* `Papers.arxiv_2206_05644.autocorr_symm_sum`: integrated autocorrelation time identity
  $\sum_{t \in \mathbb{Z}} C_t / C_0 = 1 + (2 / C_0) \sum_{n=0}^\infty C_{n+1}$ (Equation (4.4)).

## Source correspondence

* `arXiv:2206.05644v1`, Section 1 (Equation (1.3)) and Section 4 (Experiments, Equation (4.4),
  Two-Spheres model, and Ellipsoid-Sphere model).

## Formalization notes

In Section 4 (Experiments), the benchmark parameters $c_1 = (0, 0, 1)$, $c_2 = (0, -1, 0)$,
$r_1 = \sqrt{2}$, and $s = (2, 3, 5)$ yield an empty constraint surface $S = \emptyset$ because
$q_1(x) = 0$ implies $q_2(x) \le -53/210 < 0$. Both this emptiness result and non-constancy of
$\det(\nabla q(x)^T \nabla q(x))$ for non-empty sphere-ellipsoid intersections are proved below.
-/

public section

open MeasureTheory Set Filter
open scoped Matrix InnerProductSpace Topology Asymptotics

namespace Papers.arxiv_2206_05644

/-! ### 1. Differential Helpers for Quadratic Coordinate Constraints -/

private noncomputable def coordProjCLM (n : ℕ) (k : Fin n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma hasFDerivAt_coord_sub_sq {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (k : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y.ofLp k - c.ofLp k) ^ 2)
      ((2 * (x.ofLp k - c.ofLp k)) • coordProjCLM n k) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k - c.ofLp k)
      (coordProjCLM n k) x :=
    (coordProjCLM n k).hasFDerivAt.sub_const (c.ofLp k)
  have hfn : (fun y : EuclideanSpace ℝ (Fin n) ↦ (y.ofLp k - c.ofLp k) ^ 2) =
      fun y ↦ (y.ofLp k - c.ofLp k) * (y.ofLp k - c.ofLp k) := by
    ext y; rw [pow_two]
  have hder : (x.ofLp k - c.ofLp k) • coordProjCLM n k +
      (x.ofLp k - c.ofLp k) • coordProjCLM n k =
      (2 * (x.ofLp k - c.ofLp k)) • coordProjCLM n k := by
    ext v; simp; ring
  rw [hfn, ← hder]
  exact h1.mul h1

private lemma hasFDerivAt_norm_sq_sub {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 - r ^ 2)
      (∑ k : Fin n, (2 * (x.ofLp k - c.ofLp k)) • coordProjCLM n k) x := by
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ k : Fin n, (y.ofLp k - c.ofLp k) ^ 2)
      (∑ k : Fin n, (2 * (x.ofLp k - c.ofLp k)) • coordProjCLM n k) x :=
    HasFDerivAt.fun_sum fun k _ ↦ hasFDerivAt_coord_sub_sq c k x
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - c‖ ^ 2 - r ^ 2) =
      fun y ↦ (∑ k : Fin n, (y.ofLp k - c.ofLp k) ^ 2) - r ^ 2 := by
    ext y
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [heq]
  exact hsum.sub_const (r ^ 2)

private lemma fderiv_twoCoord_single {n : ℕ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₀' g₁' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)}
    (hg₀ : HasFDerivAt g₀ g₀' x) (hg₁ : HasFDerivAt g₁ g₁' x)
    (j : Fin n) (i : Fin 2) :
    (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦
      (WithLp.toLp 2 ![g₀ y, g₁ y] : EuclideanSpace ℝ (Fin 2))) x
      (EuclideanSpace.single j 1)).ofLp i =
      if i = 0 then g₀' (EuclideanSpace.single j 1) else g₁' (EuclideanSpace.single j 1) := by
  let toE2 : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hvec : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ![g₀ y, g₁ y])
      (ContinuousLinearMap.pi fun k : Fin 2 ↦ if k = 0 then g₀' else g₁') x := by
    refine hasFDerivAt_pi.mpr fun k ↦ ?_
    fin_cases k
    · simpa using hg₀
    · simpa using hg₁
  have hcomp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin n) ↦
        (WithLp.toLp 2 ![g₀ y, g₁ y] : EuclideanSpace ℝ (Fin 2)))
      (toE2.comp (ContinuousLinearMap.pi fun k : Fin 2 ↦ if k = 0 then g₀' else g₁')) x :=
    toE2.hasFDerivAt.comp x hvec
  rw [hcomp.fderiv]
  fin_cases i <;> simp [toE2]

private lemma sum_coordProjCLM_single {n : ℕ} (f : Fin n → ℝ) (j : Fin n) :
    (∑ k : Fin n, f k • coordProjCLM n k) (EuclideanSpace.single j 1) = f j := by
  simp only [sum_apply, smul_apply, smul_eq_mul, coordProjCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro k _ hkj
    simp [EuclideanSpace.single, hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-! ### 1b. Quadratic Taylor Approximation of the Soft Potential (Equation (1.3)) -/

/-- Directional derivative $(Dq(x_s) v) = \nabla q(x_s)^T v$ in Euclidean coordinates. -/
theorem fderiv_apply_eq_jacobianTranspose_transpose_mulVec {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x_s v : EuclideanSpace ℝ (Fin d_a)) :
    (fderiv ℝ q x_s v).ofLp = (jacobianTranspose q x_s)ᵀ *ᵥ v.ofLp := by
  have hv : v = ∑ j : Fin d_a, v.ofLp j • EuclideanSpace.single j 1 := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single]
    · intro j _ hjk
      simp [EuclideanSpace.single, hjk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  ext i
  conv_lhs => rw [hv]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, jacobianTranspose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Squared norm $\|Dq(x_s) v\|^2 = v^T \nabla q(x_s) \nabla q(x_s)^T v$ of the linearized
constraint map (Equation (1.3)). -/
theorem norm_sq_fderiv_eq_quadratic {d_a m : ℕ}
    (q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m))
    (x_s v : EuclideanSpace ℝ (Fin d_a)) :
    ‖fderiv ℝ q x_s v‖ ^ 2 =
      dotProduct v.ofLp
        ((jacobianTranspose q x_s * (jacobianTranspose q x_s)ᵀ) *ᵥ v.ofLp) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsq : ∑ i : Fin m, ((fderiv ℝ q x_s v).ofLp i) ^ 2 =
      dotProduct ((fderiv ℝ q x_s v).ofLp) ((fderiv ℝ q x_s v).ofLp) := by
    simp [dotProduct, sq]
  rw [hsq, fderiv_apply_eq_jacobianTranspose_transpose_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- **Quadratic Taylor approximation of $U(x)$ near $x_s \in S$ (Equation (1.3))**: for any
constraint function $q$ differentiable at $x_s \in S = \{x \mid q(x) = 0\}$,
$$U(x) - (x - x_s)^T \nabla q(x_s) \nabla q(x_s)^T (x - x_s) = o(\|x - x_s\|^2)
  \quad \text{as } x \to x_s.$$ -/
theorem softPotential_isLittleO_quadratic {d_a m : ℕ}
    {q : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m)}
    {x_s : EuclideanSpace ℝ (Fin d_a)} (hx_s : x_s ∈ constraintSurface q)
    (hq : DifferentiableAt ℝ q x_s) :
    (fun x ↦ softPotential q x -
        dotProduct (x - x_s).ofLp
          ((jacobianTranspose q x_s * (jacobianTranspose q x_s)ᵀ) *ᵥ (x - x_s).ofLp))
      =o[𝓝 x_s] (fun x ↦ ‖x - x_s‖ ^ 2) := by
  have hqs0 : q x_s = 0 := (mem_constraintSurface_iff q x_s).mp hx_s
  let L : EuclideanSpace ℝ (Fin d_a) →L[ℝ] EuclideanSpace ℝ (Fin m) := fderiv ℝ q x_s
  let r : EuclideanSpace ℝ (Fin d_a) → EuclideanSpace ℝ (Fin m) := fun x ↦ q x - L (x - x_s)
  have hr_o : r =o[𝓝 x_s] (fun x ↦ x - x_s) := by
    simpa [r, L, hqs0] using hq.hasFDerivAt.isLittleO
  have hL_O : (fun x ↦ L (x - x_s)) =O[𝓝 x_s] (fun x ↦ x - x_s) :=
    L.isBigO_comp (fun x ↦ x - x_s) (𝓝 x_s)
  have hsum_O : (fun x ↦ q x + L (x - x_s)) =O[𝓝 x_s] (fun x ↦ x - x_s) := by
    have heq : (fun x ↦ q x + L (x - x_s)) = fun x ↦ r x + (2 : ℝ) • L (x - x_s) := by
      funext x
      dsimp only [r]
      module
    rw [heq]
    exact hr_o.isBigO.add (hL_O.const_smul_left (2 : ℝ))
  have hprod_o : (fun x ↦ ‖r x‖ * ‖q x + L (x - x_s)‖) =o[𝓝 x_s]
      (fun x ↦ ‖x - x_s‖ * ‖x - x_s‖) :=
    hr_o.norm_norm.mul_isBigO hsum_O.norm_norm
  have hbound : (fun x ↦ softPotential q x -
      dotProduct (x - x_s).ofLp
        ((jacobianTranspose q x_s * (jacobianTranspose q x_s)ᵀ) *ᵥ (x - x_s).ofLp))
      =O[𝓝 x_s] (fun x ↦ ‖r x‖ * ‖q x + L (x - x_s)‖) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
    rw [one_mul, softPotential_apply, ← norm_sq_fderiv_eq_quadratic,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    change ‖‖q x‖ ^ 2 - ‖L (x - x_s)‖ ^ 2‖ ≤ ‖r x‖ * ‖q x + L (x - x_s)‖
    have hdiff : ‖q x‖ ^ 2 - ‖L (x - x_s)‖ ^ 2 =
        inner ℝ (r x) (q x + L (x - x_s)) := by
      dsimp only [r]
      rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_comm (L (x - x_s)) (q x),
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    rw [hdiff, Real.norm_eq_abs]
    exact abs_real_inner_le_norm _ _
  refine hbound.trans_isLittleO (hprod_o.trans_isBigO ?_)
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)
  simp [sq]

/-! ### 2. Two-Spheres Model (Section 4, Experiments) -/

/-- Constraint function $q(x) = (|x - c_1|^2 - r_1^2, |x - c_2|^2 - r_2^2)$ for the
intersection of two spheres in $\mathbb{R}^3$ (Section 4, Experiments). -/
noncomputable def twoSpheresConstraint
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![‖x - c₁‖ ^ 2 - r₁ ^ 2, ‖x - c₂‖ ^ 2 - r₂ ^ 2]

theorem twoSpheresConstraint_def
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ) :
    twoSpheresConstraint c₁ c₂ r₁ r₂ =
      fun x ↦ WithLp.toLp 2 ![‖x - c₁‖ ^ 2 - r₁ ^ 2, ‖x - c₂‖ ^ 2 - r₂ ^ 2] := by
  ext x; rw [twoSpheresConstraint]

@[simp]
theorem twoSpheresConstraint_apply_zero
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (twoSpheresConstraint c₁ c₂ r₁ r₂ x).ofLp 0 = ‖x - c₁‖ ^ 2 - r₁ ^ 2 := by
  rw [twoSpheresConstraint]; rfl

@[simp]
theorem twoSpheresConstraint_apply_one
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (twoSpheresConstraint c₁ c₂ r₁ r₂ x).ofLp 1 = ‖x - c₂‖ ^ 2 - r₂ ^ 2 := by
  rw [twoSpheresConstraint]; rfl

theorem mem_constraintSurface_twoSpheres_iff
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ constraintSurface (twoSpheresConstraint c₁ c₂ r₁ r₂) ↔
      ‖x - c₁‖ ^ 2 = r₁ ^ 2 ∧ ‖x - c₂‖ ^ 2 = r₂ ^ 2 := by
  rw [mem_constraintSurface_iff]
  constructor
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp only [twoSpheresConstraint_apply_zero, twoSpheresConstraint_apply_one,
      WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

/-- Transposed Jacobian $\nabla q(x) \in \mathbb{R}^{3 \times 2}$ of the Two-Spheres constraint
has columns $2(x - c_1)$ and $2(x - c_2)$. -/
theorem jacobianTranspose_twoSpheresConstraint
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianTranspose (twoSpheresConstraint c₁ c₂ r₁ r₂) x =
      Matrix.of fun j i ↦ 2 * ((x - if i = 0 then c₁ else c₂).ofLp j) := by
  ext j i
  rw [jacobianTranspose_apply, Matrix.of_apply, twoSpheresConstraint_def]
  rw [fderiv_twoCoord_single (hasFDerivAt_norm_sq_sub c₁ r₁ x)
    (hasFDerivAt_norm_sq_sub c₂ r₂ x) j i]
  fin_cases i
  · simp only [WithLp.ofLp_sub, Pi.sub_apply]
    exact sum_coordProjCLM_single (fun k ↦ 2 * (x.ofLp k - c₁.ofLp k)) j
  · simp only [WithLp.ofLp_sub, Pi.sub_apply]
    exact sum_coordProjCLM_single (fun k ↦ 2 * (x.ofLp k - c₂.ofLp k)) j

/-- First sphere center $c_1 = (0, 0, 1)$ in the Two-Spheres benchmark (Section 4,
Experiments). -/
noncomputable def twoSpheresCenter1 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, 1]

/-- Second sphere center $c_2 = (0, -1, 0)$ in the Two-Spheres benchmark (Section 4,
Experiments). -/
noncomputable def twoSpheresCenter2 : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -1, 0]

/-- Common sphere radius $r_1 = r_2 = \sqrt{2}$ in the Two-Spheres benchmark (Section 4,
Experiments). -/
noncomputable def twoSpheresRadius : ℝ :=
  Real.sqrt 2

/-- Circle center $c = (0, -1/2, 1/2)$ (midpoint of $c_1$ and $c_2$) in the Two-Spheres
benchmark (Section 4, Experiments). -/
noncomputable def twoSpheresCircleCenter : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, -(1 / 2 : ℝ), 1 / 2]

/-- Normal vector $\vec{n} = (0, 1, 1)$ to the circle plane $P$ in the Two-Spheres benchmark
(Section 4, Experiments). -/
noncomputable def twoSpheresNormal : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 1, 1]

/-- Reference point $s = (1, 0, 0) \in S$ in the Two-Spheres benchmark (Section 4,
Experiments). -/
noncomputable def twoSpheresRefPoint : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- Benchmark Two-Spheres constraint function with $c_1 = (0, 0, 1)$, $c_2 = (0, -1, 0)$, and
$r_1 = r_2 = \sqrt{2}$. -/
noncomputable def twoSpheresBenchmarkConstraint :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
  twoSpheresConstraint twoSpheresCenter1 twoSpheresCenter2 twoSpheresRadius twoSpheresRadius

theorem twoSpheresBenchmarkConstraint_def :
    twoSpheresBenchmarkConstraint =
      twoSpheresConstraint twoSpheresCenter1 twoSpheresCenter2
        twoSpheresRadius twoSpheresRadius := by
  rw [twoSpheresBenchmarkConstraint]

/-- Geometric characterization of the Two-Spheres benchmark constraint surface $S$ as the circle
of radius $\sqrt{3/2}$ centered at $(0, -1/2, 1/2)$ in the plane orthogonal to $(0, 1, 1)$
(Section 4, Experiments). -/
theorem mem_twoSpheresBenchmark_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ constraintSurface twoSpheresBenchmarkConstraint ↔
      ‖x - twoSpheresCircleCenter‖ ^ 2 = 3 / 2 ∧
        inner ℝ (x - twoSpheresCircleCenter) twoSpheresNormal = 0 := by
  rw [twoSpheresBenchmarkConstraint_def, mem_constraintSurface_twoSpheres_iff]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    WithLp.ofLp_sub, Pi.sub_apply, twoSpheresCenter1, twoSpheresCenter2, twoSpheresCircleCenter,
    twoSpheresNormal, twoSpheresRadius, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩ <;> linarith
  · rintro ⟨hcirc, hplane⟩
    refine ⟨?_, ?_⟩ <;> linarith

/-- The reference point $s = (1, 0, 0)$ lies on the Two-Spheres benchmark constraint surface $S$
(Section 4, Experiments). -/
theorem twoSpheres_refPoint_mem :
    twoSpheresRefPoint ∈ constraintSurface twoSpheresBenchmarkConstraint := by
  rw [mem_twoSpheresBenchmark_iff]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    WithLp.ofLp_sub, Pi.sub_apply, twoSpheresRefPoint, twoSpheresCircleCenter, twoSpheresNormal,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  norm_num

private lemma twoSpheresBenchmark_gram_eq {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ constraintSurface twoSpheresBenchmarkConstraint) :
    (jacobianTranspose twoSpheresBenchmarkConstraint x)ᵀ *
      jacobianTranspose twoSpheresBenchmarkConstraint x = Matrix.of ![![8, 4], ![4, 8]] := by
  have hmem := hx
  rw [twoSpheresBenchmarkConstraint_def, mem_constraintSurface_twoSpheres_iff] at hmem
  rw [mem_twoSpheresBenchmark_iff] at hx
  rcases hmem with ⟨hs1, hs2⟩
  rcases hx with ⟨_, hplane⟩
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    WithLp.ofLp_sub, Pi.sub_apply, twoSpheresCenter1, twoSpheresCenter2, twoSpheresCircleCenter,
    twoSpheresNormal, twoSpheresRadius, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
    Fin.succ_zero_eq_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hs1 hs2 hplane
  ring_nf at hs1 hs2
  rw [twoSpheresBenchmarkConstraint_def, jacobianTranspose_twoSpheresConstraint]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Function.swap, Fin.sum_univ_three, twoSpheresCenter1,
      twoSpheresCenter2] <;>
    ring_nf <;>
    linarith

/-- Along the Two-Spheres benchmark constraint surface $S$, the Gram determinant
$\det(\nabla q(x)^T \nabla q(x))$ is identically equal to $48$ (Section 4, Experiments). -/
theorem twoSpheresBenchmark_gram_det_eq {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ constraintSurface twoSpheresBenchmarkConstraint) :
    Matrix.det ((jacobianTranspose twoSpheresBenchmarkConstraint x)ᵀ *
      jacobianTranspose twoSpheresBenchmarkConstraint x) = 48 := by
  rw [twoSpheresBenchmark_gram_eq hx, Matrix.det_fin_two]
  norm_num

/-- At every point $x \in S$ of the Two-Spheres benchmark constraint surface, the Gram determinant
$\det(\nabla q(x)^T \nabla q(x))$ is strictly positive (Section 4, Experiments). -/
theorem twoSpheresBenchmark_gram_det_pos {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ constraintSurface twoSpheresBenchmarkConstraint) :
    0 < Matrix.det ((jacobianTranspose twoSpheresBenchmarkConstraint x)ᵀ *
      jacobianTranspose twoSpheresBenchmarkConstraint x) := by
  rw [twoSpheresBenchmark_gram_det_eq hx]
  norm_num

/-- At every point $x \in S$ of the Two-Spheres benchmark constraint surface, the Gram matrix
$\nabla q(x)^T \nabla q(x)$ is positive definite (so $\nabla q(x)$ has full column rank $2$,
Section 4, Experiments). -/
theorem twoSpheresBenchmark_gram_posDef {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ constraintSurface twoSpheresBenchmarkConstraint) :
    ((jacobianTranspose twoSpheresBenchmarkConstraint x)ᵀ *
      jacobianTranspose twoSpheresBenchmarkConstraint x).PosDef := by
  rw [twoSpheresBenchmark_gram_eq hx]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v hv
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hquad : star v ⬝ᵥ ((Matrix.of ![![(8 : ℝ), 4], ![4, 8]]) *ᵥ v) =
        4 * (v 0 + v 1) ^ 2 + 4 * (v 0) ^ 2 + 4 * (v 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    rcases hv_ne with h0 | h1
    · have : 0 < 4 * (v 0) ^ 2 := by positivity
      linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
    · have : 0 < 4 * (v 1) ^ 2 := by positivity
      linarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]

/-! ### 3. Ellipsoid-Sphere Model (Section 4, Experiments) -/

/-- Constraint function $q(x) = (q_0(x), q_1(x))$ for the intersection of a sphere centered at
$c_1$ of radius $r_1$ and an axis-aligned ellipsoid centered at $c_2$ with semi-axes
$(s_0, s_1, s_2)$ in $\mathbb{R}^3$ (Section 4, Experiments). -/
noncomputable def ellipsoidSphereConstraint
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ : ℝ) (s : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![
    ‖x - c₁‖ ^ 2 - r₁ ^ 2,
    (∑ k : Fin 3, (x.ofLp k - c₂.ofLp k) ^ 2 / (s k) ^ 2) - 1
  ]

theorem ellipsoidSphereConstraint_def
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ : ℝ) (s : Fin 3 → ℝ) :
    ellipsoidSphereConstraint c₁ c₂ r₁ s = fun x ↦ WithLp.toLp 2 ![
      ‖x - c₁‖ ^ 2 - r₁ ^ 2,
      (∑ k : Fin 3, (x.ofLp k - c₂.ofLp k) ^ 2 / (s k) ^ 2) - 1
    ] := by
  ext x; rw [ellipsoidSphereConstraint]

@[simp]
theorem ellipsoidSphereConstraint_apply_zero
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ : ℝ) (s : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (ellipsoidSphereConstraint c₁ c₂ r₁ s x).ofLp 0 = ‖x - c₁‖ ^ 2 - r₁ ^ 2 := by
  rw [ellipsoidSphereConstraint]; rfl

@[simp]
theorem ellipsoidSphereConstraint_apply_one
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ : ℝ) (s : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (ellipsoidSphereConstraint c₁ c₂ r₁ s x).ofLp 1 =
      (∑ k : Fin 3, (x.ofLp k - c₂.ofLp k) ^ 2 / (s k) ^ 2) - 1 := by
  rw [ellipsoidSphereConstraint]; rfl

theorem mem_constraintSurface_ellipsoidSphere_iff
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ : ℝ) (s : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ constraintSurface (ellipsoidSphereConstraint c₁ c₂ r₁ s) ↔
      ‖x - c₁‖ ^ 2 = r₁ ^ 2 ∧
        ∑ k : Fin 3, (x.ofLp k - c₂.ofLp k) ^ 2 / (s k) ^ 2 = 1 := by
  rw [mem_constraintSurface_iff]
  constructor
  · intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    simp only [ellipsoidSphereConstraint_apply_zero, ellipsoidSphereConstraint_apply_one,
      WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> simp [h0, h1]

private lemma hasFDerivAt_ellipsoid_quad (c₂ : EuclideanSpace ℝ (Fin 3)) (s : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (∑ k : Fin 3, (y.ofLp k - c₂.ofLp k) ^ 2 / (s k) ^ 2) - 1)
      (∑ k : Fin 3, (2 * (x.ofLp k - c₂.ofLp k) / (s k) ^ 2) • coordProjCLM 3 k) x := by
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        ∑ k : Fin 3, (y.ofLp k - c₂.ofLp k) ^ 2 / (s k) ^ 2)
      (∑ k : Fin 3, (2 * (x.ofLp k - c₂.ofLp k) / (s k) ^ 2) • coordProjCLM 3 k) x := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hk := (hasFDerivAt_coord_sub_sq c₂ k x).mul_const ((s k) ^ 2)⁻¹
    convert hk using 1
    · ext y
      rw [div_eq_mul_inv]
    · ext v
      simp only [smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
  exact hsum.sub_const 1

/-- Transposed Jacobian $\nabla q(x) \in \mathbb{R}^{3 \times 2}$ of the Ellipsoid-Sphere
constraint has columns $2(x - c_1)$ and $(2(x_j - c_{2,j})/s_j^2)_{j=1}^3$. -/
theorem jacobianTranspose_ellipsoidSphereConstraint
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ : ℝ) (s : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    jacobianTranspose (ellipsoidSphereConstraint c₁ c₂ r₁ s) x =
      Matrix.of fun j i ↦
        if i = 0 then 2 * (x.ofLp j - c₁.ofLp j)
        else 2 * (x.ofLp j - c₂.ofLp j) / (s j) ^ 2 := by
  ext j i
  rw [jacobianTranspose_apply, Matrix.of_apply, ellipsoidSphereConstraint_def]
  rw [fderiv_twoCoord_single (hasFDerivAt_norm_sq_sub c₁ r₁ x)
    (hasFDerivAt_ellipsoid_quad c₂ s x) j i]
  fin_cases i
  · exact sum_coordProjCLM_single (fun k ↦ 2 * (x.ofLp k - c₁.ofLp k)) j
  · exact sum_coordProjCLM_single (fun k ↦ 2 * (x.ofLp k - c₂.ofLp k) / (s k) ^ 2) j

/-- Explicit Gram determinant formula for the Ellipsoid-Sphere constraint function. -/
theorem ellipsoidSphere_gram_det_eq
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) (r₁ : ℝ) (s : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix.det ((jacobianTranspose (ellipsoidSphereConstraint c₁ c₂ r₁ s) x)ᵀ *
      jacobianTranspose (ellipsoidSphereConstraint c₁ c₂ r₁ s) x) =
      (∑ k : Fin 3, (2 * (x.ofLp k - c₁.ofLp k)) ^ 2) *
        (∑ k : Fin 3, (2 * (x.ofLp k - c₂.ofLp k) / (s k) ^ 2) ^ 2) -
        (∑ k : Fin 3,
          (2 * (x.ofLp k - c₁.ofLp k)) * (2 * (x.ofLp k - c₂.ofLp k) / (s k) ^ 2)) ^ 2 := by
  rw [jacobianTranspose_ellipsoidSphereConstraint, Matrix.det_fin_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

/-- Ellipsoid semi-axes $s = (2, 3, 5)$ specified in Section 4 (Experiments). -/
def ellipsoidSphereBenchmarkAxes : Fin 3 → ℝ :=
  ![2, 3, 5]

/-- Ellipsoid-Sphere constraint with the Section 4 (Experiments) parameters $c_1 = (0, 0, 1)$,
$c_2 = (0, -1, 0)$, $r_1 = \sqrt{2}$, and $s = (2, 3, 5)$. -/
noncomputable def ellipsoidSphereBenchmarkConstraint :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
  ellipsoidSphereConstraint twoSpheresCenter1 twoSpheresCenter2 twoSpheresRadius
    ellipsoidSphereBenchmarkAxes

theorem ellipsoidSphereBenchmarkConstraint_def :
    ellipsoidSphereBenchmarkConstraint =
      ellipsoidSphereConstraint twoSpheresCenter1 twoSpheresCenter2 twoSpheresRadius
        ellipsoidSphereBenchmarkAxes := by
  rw [ellipsoidSphereBenchmarkConstraint]

/-- For the Section 4 (Experiments) parameter choice $c_1 = (0, 0, 1)$, $c_2 = (0, -1, 0)$,
$r_1 = \sqrt{2}$, and $s = (2, 3, 5)$, the sphere $q_1(x) = 0$ lies strictly inside the ellipsoid
$q_2(x) < 0$, so the hard constraint surface $S$ is empty. -/
theorem constraintSurface_ellipsoidSphereBenchmark_eq_empty :
    constraintSurface ellipsoidSphereBenchmarkConstraint = ∅ := by
  ext x
  simp only [mem_empty_iff_false, iff_false]
  rw [ellipsoidSphereBenchmarkConstraint, mem_constraintSurface_ellipsoidSphere_iff]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    WithLp.ofLp_sub, Pi.sub_apply, twoSpheresCenter1, twoSpheresCenter2, twoSpheresRadius,
    ellipsoidSphereBenchmarkAxes, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rintro ⟨hs, he⟩
  have hsq1 : 0 ≤ (x.ofLp 1 - 4 / 5) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (x.ofLp 2 - 25 / 21) ^ 2 := sq_nonneg _
  linarith

/-- On a non-empty intersection of a sphere and an ellipsoid in $\mathbb{R}^3$ (for instance
$c_1 = (0, 0, 1)$, $c_2 = (0, -1, 0)$, $r_1 = \sqrt{2}$, and semi-axes $s = (5/3, 2, 5/4)$),
the Gram determinant $\det(\nabla q(x)^T \nabla q(x))$ is non-constant along $S$
(Section 4, Experiments). -/
theorem ellipsoidSphere_gram_det_nonconst :
    let q := ellipsoidSphereConstraint twoSpheresCenter1 twoSpheresCenter2 twoSpheresRadius
      ![5 / 3, 2, 5 / 4]
    ∃ x₁ ∈ constraintSurface q, ∃ x₂ ∈ constraintSurface q,
      Matrix.det ((jacobianTranspose q x₁)ᵀ * jacobianTranspose q x₁) ≠
        Matrix.det ((jacobianTranspose q x₂)ᵀ * jacobianTranspose q x₂) := by
  dsimp only
  let q := ellipsoidSphereConstraint twoSpheresCenter1 twoSpheresCenter2 twoSpheresRadius
    ![5 / 3, 2, 5 / 4]
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
  let x₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 1]
  refine ⟨x₁, ?_, x₂, ?_, ?_⟩
  · rw [mem_constraintSurface_ellipsoidSphere_iff]
    simp only [x₁, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
      WithLp.ofLp_sub, Pi.sub_apply, twoSpheresCenter1, twoSpheresCenter2, twoSpheresRadius,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · rw [mem_constraintSurface_ellipsoidSphere_iff]
    simp only [x₂, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
      WithLp.ofLp_sub, Pi.sub_apply, twoSpheresCenter1, twoSpheresCenter2, twoSpheresRadius,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · simp only [x₁, x₂, ellipsoidSphere_gram_det_eq, Fin.sum_univ_three,
      twoSpheresCenter1, twoSpheresCenter2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
    norm_num

/-! ### 4. Integrated Autocorrelation Time Identity (Section 4, Equation (4.4)) -/

/-- Integrated autocorrelation time decomposition (Section 4, Equation (4.4)): for any even
summable autocovariance sequence `C : ℤ → ℝ` with nonzero variance `C 0 ≠ 0`,
$\sum_{t \in \mathbb{Z}} C_t / C_0 = 1 + (2 / C_0) \sum_{n=0}^\infty C_{n+1}$. -/
theorem autocorr_symm_sum (C : ℤ → ℝ) (h_even : ∀ t : ℤ, C (-t) = C t)
    (h_sum : Summable C) (hC0 : C 0 ≠ 0) :
    (∑' t : ℤ, C t / C 0) = 1 + (2 / C 0) * ∑' n : ℕ, C (n + 1 : ℤ) := by
  have h_even' : C.Even := fun t ↦ h_even t
  have h_int : ∑' t : ℤ, C t = C 0 + 2 * ∑' n : ℕ+, C n := by
    simpa [nsmul_eq_mul] using tsum_int_eq_zero_add_two_mul_tsum_pnat h_even' h_sum
  have h_pnat : (∑' n : ℕ+, C n) = ∑' n : ℕ, C (n + 1 : ℤ) := by
    change (∑' n : ℕ+, C (n : ℕ)) = ∑' n : ℕ, C ((n + 1 : ℕ) : ℤ)
    exact tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ C n)
  rw [tsum_div_const, h_int, h_pnat, add_div, div_self hC0]
  ring

end Papers.arxiv_2206_05644
