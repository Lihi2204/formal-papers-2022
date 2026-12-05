module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Malovichko, A. Orazbayev, N. Khokhlov,
   "Iterative PDE-constrained optimization for seismic full-waveform inversion",
   arXiv:2204.06489 (v1), https://arxiv.org/abs/2204.06489. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reduced-Space and Full-Space Gauss–Newton KKT Formulations for Seismic FWI

Formalization of the discrete reduced-space Gauss–Newton (RSGN) inversion and the full-space
PDE-constrained Gauss–Newton (FSGN) Karush–Kuhn–Tucker (KKT) system from Malovichko, Orazbayev,
and Khokhlov, *Iterative PDE-constrained optimization for seismic full-waveform inversion*
(`arXiv:2204.06489v1`), in Lean with standard axioms:

1. **Euclidean $\ell_2$ norm bridge (`l2Norm`)**: finite-dimensional complex $\ell_2$ norm via
   `WithLp.toLp 2`, sum-of-squares and inner-product representations, 3-block norm identity on
   `Matrix.vec3`, and exact real-part polarization formulas.
2. **Reduced-space Gauss–Newton inversion**: data residual $r = d - Q u_n$, model update
   $s_{n+1} = s_n + \delta s$, Tikhonov regularization matrix $L = \varepsilon I$, weighted
   discrete Gauss–Newton objective $\Phi(\delta s)$, sensitivity Jacobian $J = Q A^{-1} P$,
   weighted observation Gram matrix $F = Q^* W^T W Q$, regularized Gauss–Newton Hessian
   $H = J^* W^T W J + L$, repaired normal-equation right-hand side $g = J^* W^T W r - L s_n$,
   exact quadratic perturbation expansion, global minimization equivalence with the normal system
   $H \delta s = g$, positive-definiteness and unique solvability for $\varepsilon > 0$, and
   multi-source block-diagonal sum decomposition across $K$ independent seismic sources.
3. **Full-space Gauss–Newton KKT formulation**: PDE-constrained objective $\Psi(\delta u, \delta s)$
   subject to $A \delta u = P \delta s$, equivalence between constrained full-space minimization
   and reduced-space minimization, complex and real-valued Lagrangians, $3 \times 3$ block KKT
   matrix $\mathcal{M}$ and right-hand side $b$ built on `Matrix.fromBlocks3` and `Matrix.vec3`,
   componentwise KKT optimality equivalence, global Lagrangian saddle-point characterization,
   Schur-complement elimination back to the reduced normal equations (with the unweighted $W = I$
   specialization), nonsingularity and unique solvability for invertible $A$ and $\varepsilon > 0$,
   equality of the KKT and reduced-space parameter updates $\delta s$, and Hermitian indefiniteness
   of $\mathcal{M}$ whenever $A \neq 0$.

## Main declarations

- $\ell_2$ norm bridge: `Papers.arxiv_2204_06489.l2Norm`, `l2Norm_def`, `l2Norm_sq_eq_sum`,
  `ofReal_l2Norm_sq`, `l2Norm_sq_eq_re_star_dotProduct`, `l2Norm_vec3_sq`.
- Reduced-space Gauss–Newton: `dataResidual`, `modelUpdateStep`, `regMatrix`, `reducedObjective`,
  `jacobianMatrix`, `weightedObsGram`, `reducedHessian`, `reducedRhs`,
  `reducedHessian_jacobianMatrix_eq`, `reducedRhs_one_weight`, `reducedObjective_add`,
  `isGlobalMin_reducedObjective_iff_normalSystem`, `posDef_reducedHessian_of_pos`,
  `existsUnique_reducedNormalSystem_of_pos`, `isStrictGlobalMin_reducedObjective_of_pos`,
  `reducedHessian_multiSource_eq_sum`, `reducedRhs_multiSource_eq_sum`.
- Full-space Gauss–Newton & KKT: `fullSpaceObjective`, `isConstrainedMin_fullSpaceObjective_iff`,
  `existsUnique_constrainedMin_fullSpaceObjective`, `fullSpaceLagrangianComplex`,
  `fullSpaceLagrangian`, `kktMatrix`, `kktRhs`, `kktMatrix_mulVec_vec3_eq_kktRhs_iff`,
  `isSaddlePoint_fullSpaceLagrangian_iff_kkt`, `kktMatrix_mulVec_vec3_iff_normalSystem`,
  `kkt_unweighted_elim_eq`, `isUnit_kktMatrix_iff`, `isUnit_kktMatrix_of_pos`,
  `existsUnique_kkt_solution_of_pos`, `kkt_controlUpdate_eq_reducedNormal`,
  `isHermitian_kktMatrix`, `kktMatrix_indefinite`.
- Source discrepancy counterexamples & multi-source witness:
  `erratum_weighted_reducedRhs_counterexample`, `erratum_weighted_kktElim_counterexample`,
  `exists_twoSource_kkt_saddlePoint_witness`.

## Source correspondence

Corresponds to Sections 3 and 4 of `fwi-oc.tex`
(`arXiv:2204.06489v1`, lines 273–529):
- Lines 291–306, : `modelUpdateStep`, `dataResidual`,
  `reducedObjective`.
- Lines 320–385, , , ,
  , : `regMatrix`, `jacobianMatrix`,
  `reducedHessian`, `reducedRhs`, `reducedObjective_add`,
  `isGlobalMin_reducedObjective_iff_normalSystem`, `posDef_reducedHessian_of_pos`,
  `existsUnique_reducedNormalSystem_of_pos`.
- Lines 392–398, : `reducedHessian_multiSource_eq_sum`,
  `reducedRhs_multiSource_eq_sum`.
- Lines 416–440, : `fullSpaceObjective`,
  `fullSpaceObjective_nonneg`, `reg_le_fullSpaceObjective`,
  `fullSpaceObjective_restrict_eq_reducedObjective`, `isConstrainedMin_fullSpaceObjective_iff`,
  `existsUnique_constrainedMin_fullSpaceObjective`.
- Lines 442–493, : `fullSpaceLagrangianComplex`, `fullSpaceLagrangian`,
  `weightedObsGram`, `kktMatrix`, `kktRhs`, `kktMatrix_mulVec_vec3_eq_kktRhs_iff`,
  `isSaddlePoint_fullSpaceLagrangian_iff_kkt`.
- Lines 495–528, , , :
  `kktMatrix_mulVec_vec3_iff_normalSystem`, `kkt_unweighted_elim_eq`, `isUnit_kktMatrix_iff`,
  `existsUnique_kkt_solution_of_pos`, `kkt_controlUpdate_eq_reducedNormal`,
  `isHermitian_kktMatrix`, `kktMatrix_indefinite`.

## Formalization Notes

Two minor weighting-matrix discrepancies in Sections 3 and 4 of `arXiv:2204.06489v1` are repaired
in the main statements and documented with explicit counterexamples on `Fin 1`:

1. **Normal-equation right-hand side weighting (, line 370, and
   )**: Differentiating the weighted misfit
   $\frac{1}{2}\|W(r - Q G \delta s)\|_2^2 + \frac{\varepsilon}{2}\|s_n + \delta s\|_2^2$ gives the
   right-hand side $G^* Q^* W^T W r - L s_n = J^* W^T W r - L s_n$ (matching the first block
   $Q^* W^T W r$ of the KKT right-hand side in , line 485), whereas lines 325, 370,
   and 397 write $W^T G^* Q^* r - L s_n$, $W^T J^* r - L s_n$, and
   $\sum_{j=0}^{K-1} W_j^T J_j^* r_j - L s_n$. When receiver and parameter dimensions differ,
   $W^T$ and $J^*$ are not conformable in that order; when they coincide and $W = 2 I$ is a real
   diagonal weight matrix, the expression $W^T J^* r - L s_n$ misses a factor of $W$ and does not
   yield the minimizer of
   (`erratum_weighted_reducedRhs_counterexample`). When $W = I$, both expressions coincide
   (`reducedRhs_one_weight`).
2. **Omitted $W^T W$ weight factor during Schur elimination ( and
   )**: Eliminating $\delta u = A^{-1} P \delta s$ from the
   weighted KKT system  (with $F = Q^* W^T W Q$ and first-block right-hand side
   $Q^* W^T W r$) yields $\lambda = A^{-*}(Q^* W^T W r - F A^{-1} P \delta s)$ and
   $(P^* A^{-*} F A^{-1} P + L)\delta s = P^* A^{-*} Q^* W^T W r - L s_n$
   (`kktMatrix_mulVec_vec3_iff_normalSystem`). Lines 507 and 515 omit $W^T W$, writing the
   unweighted formulas that hold verbatim for $W = I$ (`kkt_unweighted_elim_eq`) but differ when
   $W = 2 I$ (`erratum_weighted_kktElim_counterexample`).
-/

public section

open Matrix
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2204_06489

/-! ### 1. Euclidean $\ell_2$ Norm Bridge on Finite Complex Grid Vectors -/

section L2Norm

/-- Euclidean $\ell_2$ norm $\|v\|_2$ of a finite-dimensional complex vector `v : I → ℂ`, defined
via the canonical `PiLp 2` norm `‖WithLp.toLp 2 v‖`. -/
noncomputable def l2Norm {I : Type*} [Fintype I] (v : I → ℂ) : ℝ := ‖WithLp.toLp 2 v‖

/-- Definitional unfolding of `l2Norm`. -/
theorem l2Norm_def {I : Type*} [Fintype I] (v : I → ℂ) : l2Norm v = ‖WithLp.toLp 2 v‖ := by rfl

/-- The $\ell_2$ norm of the zero vector vanishes. -/
@[simp, grind =]
theorem l2Norm_zero {I : Type*} [Fintype I] : l2Norm (0 : I → ℂ) = 0 := by simp [l2Norm]

/-- The $\ell_2$ norm is invariant under negation. -/
@[simp, grind =]
theorem l2Norm_neg {I : Type*} [Fintype I] (v : I → ℂ) : l2Norm (-v) = l2Norm v := by
  change ‖-WithLp.toLp 2 v‖ = ‖WithLp.toLp 2 v‖; exact norm_neg _

/-- The $\ell_2$ norm is nonnegative. -/
theorem l2Norm_nonneg {I : Type*} [Fintype I] (v : I → ℂ) : 0 ≤ l2Norm v := norm_nonneg _

/-- The $\ell_2$ norm vanishes if and only if the vector vanishes. -/
@[simp, grind =]
theorem l2Norm_eq_zero_iff {I : Type*} [Fintype I] {v : I → ℂ} : l2Norm v = 0 ↔ v = 0 := by
  rw [l2Norm, norm_eq_zero]
  exact ⟨fun h ↦ WithLp.toLp_injective 2 h, fun h ↦ by simp [h]⟩

/-- The $\ell_2$ norm is strictly positive if and only if the vector is nonzero. -/
theorem l2Norm_pos_iff {I : Type*} [Fintype I] {v : I → ℂ} : 0 < l2Norm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (l2Norm_nonneg v), ne_comm, ne_eq, l2Norm_eq_zero_iff]

/-- Triangle inequality for `l2Norm`. -/
theorem l2Norm_add_le {I : Type*} [Fintype I] (u v : I → ℂ) :
    l2Norm (u + v) ≤ l2Norm u + l2Norm v := by
  change ‖WithLp.toLp 2 u + WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 u‖ + ‖WithLp.toLp 2 v‖
  exact norm_add_le _ _

/-- Complex scalar homogeneity of `l2Norm`. -/
theorem l2Norm_smul {I : Type*} [Fintype I] (c : ℂ) (v : I → ℂ) :
    l2Norm (c • v) = ‖c‖ * l2Norm v := by
  change ‖c • WithLp.toLp 2 v‖ = ‖c‖ * ‖WithLp.toLp 2 v‖
  exact norm_smul c (WithLp.toLp 2 v)

/-- Squared $\ell_2$ norm as the sum of squared component moduli. -/
theorem l2Norm_sq_eq_sum {I : Type*} [Fintype I] (v : I → ℂ) :
    l2Norm v ^ 2 = ∑ i : I, ‖v i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : I ↦ ℂ) (WithLp.toLp 2 v)

/-- Coercing `l2Norm v ^ 2` to `ℂ` yields the Hermitian inner product `star v ⬝ᵥ v`. -/
theorem ofReal_l2Norm_sq {I : Type*} [Fintype I] (v : I → ℂ) :
    ((l2Norm v ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  rw [l2Norm_sq_eq_sum, Complex.ofReal_sum, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Squared $\ell_2$ norm equals the real part of the Hermitian dot product `star v ⬝ᵥ v`. -/
theorem l2Norm_sq_eq_re_star_dotProduct {I : Type*} [Fintype I] (v : I → ℂ) :
    l2Norm v ^ 2 = (star v ⬝ᵥ v).re := by
  have h := congrArg Complex.re (ofReal_l2Norm_sq v); rwa [Complex.ofReal_re] at h

/-- Squared $\ell_2$ norm of `Matrix.vec3 x y z` splits additively across its three blocks. -/
@[simp, grind =]
theorem l2Norm_vec3_sq {I₁ I₂ I₃ : Type*} [Fintype I₁] [Fintype I₂] [Fintype I₃]
    (x : I₁ → ℂ) (y : I₂ → ℂ) (z : I₃ → ℂ) :
    l2Norm (Matrix.vec3 x y z) ^ 2 = l2Norm x ^ 2 + l2Norm y ^ 2 + l2Norm z ^ 2 := by
  simp only [l2Norm_sq_eq_sum, Fintype.sum_sum_type, Matrix.vec3_inl_inl, Matrix.vec3_inl_inr,
    Matrix.vec3_inr]

private theorem re_star_dotProduct_comm {I : Type*} [Fintype I] (u v : I → ℂ) :
    (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  have h : star (star v ⬝ᵥ u) = star u ⬝ᵥ v := by rw [star_dotProduct, star_star, dotProduct_comm]
  rw [← h, RCLike.star_def, Complex.conj_re]

private theorem re_star_mulVec_dotProduct {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (x : J → ℂ) (y : I → ℂ) :
    (star (M *ᵥ x) ⬝ᵥ y).re = (star x ⬝ᵥ (Mᴴ *ᵥ y)).re := by rw [star_mulVec, dotProduct_mulVec]

private theorem re_star_dotProduct_mulVec {I J : Type*} [Fintype I] [Fintype J]
    (y : I → ℂ) (M : Matrix I J ℂ) (x : J → ℂ) :
    (star y ⬝ᵥ (M *ᵥ x)).re = (star x ⬝ᵥ (Mᴴ *ᵥ y)).re := by
  rw [re_star_dotProduct_comm, re_star_mulVec_dotProduct]

private theorem l2Norm_add_sq {I : Type*} [Fintype I] (u v : I → ℂ) :
    l2Norm (u + v) ^ 2 = l2Norm u ^ 2 + 2 * (star v ⬝ᵥ u).re + l2Norm v ^ 2 := by
  rw [l2Norm_sq_eq_re_star_dotProduct, l2Norm_sq_eq_re_star_dotProduct,
    l2Norm_sq_eq_re_star_dotProduct, star_add, add_dotProduct, dotProduct_add, dotProduct_add,
    Complex.add_re, Complex.add_re, Complex.add_re, re_star_dotProduct_comm u v]
  ring

private theorem l2Norm_sub_sq {I : Type*} [Fintype I] (u v : I → ℂ) :
    l2Norm (u - v) ^ 2 = l2Norm u ^ 2 - 2 * (star v ⬝ᵥ u).re + l2Norm v ^ 2 := by
  rw [sub_eq_add_neg, l2Norm_add_sq, star_neg, neg_dotProduct, Complex.neg_re, l2Norm_neg]; ring

private theorem conjTranspose_map_ofReal {I J : Type*} (W : Matrix I J ℝ) :
    (W.map Complex.ofReal)ᴴ = Wᵀ.map Complex.ofReal := by ext i j; simp [conjTranspose_apply]

private theorem eq_zero_of_quadratic_nonneg {I : Type*} [Fintype I] {g : I → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hquad : ∀ t : ℝ, 0 ≤ -t * l2Norm g ^ 2 + t ^ 2 * C) : g = 0 := by
  by_contra hg
  have hpos : 0 < l2Norm g ^ 2 := sq_pos_of_pos (l2Norm_pos_iff.mpr hg)
  let t : ℝ := l2Norm g ^ 2 / (2 * (C + 1))
  have ht : 0 < t := div_pos hpos (by linarith)
  have heq : t * (C + 1) = l2Norm g ^ 2 / 2 := by dsimp [t]; field_simp
  have htC : t * C < l2Norm g ^ 2 / 2 := by nlinarith
  have hneg : -t * l2Norm g ^ 2 + t ^ 2 * C < 0 := by nlinarith
  linarith [hquad t]

end L2Norm

/-! ### 2. Reduced-Space Gauss–Newton Inversion -/

section ReducedSpace

variable {UIdx SIdx DIdx : Type*}

/-- Receiver data residual `r = d - Q *ᵥ u_n` comparing observed data `d` to `Q *ᵥ u_n`. -/
def dataResidual [Fintype UIdx] (d : DIdx → ℂ) (Q : Matrix DIdx UIdx ℂ) (u_n : UIdx → ℂ) :
    DIdx → ℂ := d - Q *ᵥ u_n

/-- Definitional unfolding of `dataResidual`. -/
theorem dataResidual_def [Fintype UIdx] (d : DIdx → ℂ) (Q : Matrix DIdx UIdx ℂ) (u_n : UIdx → ℂ) :
    dataResidual d Q u_n = d - Q *ᵥ u_n := by rfl

/-- Entrywise evaluation of `dataResidual`. -/
@[simp, grind =]
theorem dataResidual_apply [Fintype UIdx] (d : DIdx → ℂ) (Q : Matrix DIdx UIdx ℂ)
    (u_n : UIdx → ℂ) (i : DIdx) : dataResidual d Q u_n i = d i - (Q *ᵥ u_n) i := by rfl

/-- Additive Gauss–Newton model parameter update `s_{n+1} = s_n + δs`. -/
def modelUpdateStep (s_n δs : SIdx → ℂ) : SIdx → ℂ := s_n + δs

/-- Definitional unfolding of `modelUpdateStep`. -/
theorem modelUpdateStep_def (s_n δs : SIdx → ℂ) : modelUpdateStep s_n δs = s_n + δs := by rfl

/-- Entrywise evaluation of `modelUpdateStep`. -/
@[simp, grind =]
theorem modelUpdateStep_apply (s_n δs : SIdx → ℂ) (j : SIdx) :
    modelUpdateStep s_n δs j = s_n j + δs j := by rfl

/-- Scalar Tikhonov regularization matrix `L = ε I` on the discrete parameter space `SIdx`. -/
def regMatrix (SIdx : Type*) [DecidableEq SIdx] (ε : ℝ) : Matrix SIdx SIdx ℂ :=
  (ε : ℂ) • (1 : Matrix SIdx SIdx ℂ)

/-- Definitional unfolding of `regMatrix`. -/
theorem regMatrix_def (SIdx : Type*) [DecidableEq SIdx] (ε : ℝ) :
    regMatrix SIdx ε = (ε : ℂ) • (1 : Matrix SIdx SIdx ℂ) := by rfl

/-- Applying `regMatrix SIdx ε` to a vector scales it by `(ε : ℂ)`. -/
@[simp, grind =]
theorem regMatrix_mulVec [Fintype SIdx] [DecidableEq SIdx] (ε : ℝ) (v : SIdx → ℂ) :
    regMatrix SIdx ε *ᵥ v = (ε : ℂ) • v := by rw [regMatrix, smul_mulVec, one_mulVec]

/-- `regMatrix SIdx ε` is Hermitian for every real parameter `ε`. -/
theorem isHermitian_regMatrix [DecidableEq SIdx] (ε : ℝ) : (regMatrix SIdx ε).IsHermitian := by
  rw [regMatrix, IsHermitian, conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    conjTranspose_one]

/-- `regMatrix SIdx ε` is positive semidefinite when `0 ≤ ε`. -/
theorem posSemidef_regMatrix [DecidableEq SIdx] {ε : ℝ} (hε : 0 ≤ ε) :
    (regMatrix SIdx ε).PosSemidef :=
  PosSemidef.one.smul (RCLike.nonneg_iff.mpr ⟨by simpa using hε, by simp⟩)

/-- `regMatrix SIdx ε` is positive definite when `0 < ε`. -/
theorem posDef_regMatrix [DecidableEq SIdx] {ε : ℝ} (hε : 0 < ε) :
    (regMatrix SIdx ε).PosDef :=
  PosDef.one.smul (RCLike.pos_iff.mpr ⟨by simpa using hε, by simp⟩)

/-- `regMatrix SIdx ε` is an invertible matrix whenever `ε ≠ 0`. -/
theorem isUnit_regMatrix [Fintype SIdx] [DecidableEq SIdx] {ε : ℝ} (hε : ε ≠ 0) :
    IsUnit (regMatrix SIdx ε) := by
  refine isUnit_iff_exists_inv.mpr ⟨((ε⁻¹ : ℝ) : ℂ) • (1 : Matrix SIdx SIdx ℂ), ?_⟩
  rw [regMatrix, smul_mul_smul_comm, Matrix.one_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hε,
    Complex.ofReal_one, one_smul]

/-- Discrete reduced-space Tikhonov Gauss–Newton objective
$\Phi(\delta s) = \frac{1}{2}\|W(r - Q G \delta s)\|_2^2
+ \frac{\varepsilon}{2}\|s_n + \delta s\|_2^2$. -/
noncomputable def reducedObjective [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (G : Matrix UIdx SIdx ℂ)
    (r : DIdx → ℂ) (ε : ℝ) (s_n δs : SIdx → ℂ) : ℝ :=
  (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - (Q * G) *ᵥ δs)) ^ 2 +
    (ε / 2) * l2Norm (s_n + δs) ^ 2

/-- Definitional unfolding of `reducedObjective`. -/
theorem reducedObjective_def [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (G : Matrix UIdx SIdx ℂ)
    (r : DIdx → ℂ) (ε : ℝ) (s_n δs : SIdx → ℂ) :
    reducedObjective W Q G r ε s_n δs =
      (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - (Q * G) *ᵥ δs)) ^ 2 +
        (ε / 2) * l2Norm (s_n + δs) ^ 2 := by rfl

/-- Discrete reduced-space Jacobian matrix $J = Q A^{-1} P$. -/
noncomputable def jacobianMatrix [Fintype UIdx] [DecidableEq UIdx]
    (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    Matrix DIdx SIdx ℂ := Q * A⁻¹ * P

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def [Fintype UIdx] [DecidableEq UIdx]
    (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    jacobianMatrix Q A P = Q * A⁻¹ * P := by rfl

/-- Weighted observation Gram matrix $F = Q^* W^T W Q$ on the discrete state space. -/
def weightedObsGram [Fintype DIdx] (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) :
    Matrix UIdx UIdx ℂ := Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal) * Q

/-- Definitional unfolding of `weightedObsGram`. -/
theorem weightedObsGram_def [Fintype DIdx] (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) :
    weightedObsGram Q W = Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal) * Q := by rfl

/-- Factorization of `weightedObsGram Q W` as a Hermitian square `(W_ℂ * Q)ᴴ * (W_ℂ * Q)`. -/
theorem weightedObsGram_eq_conjTranspose_mul_self [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) :
    weightedObsGram Q W = (W.map Complex.ofReal * Q)ᴴ * (W.map Complex.ofReal * Q) := by
  rw [weightedObsGram, conjTranspose_mul, conjTranspose_map_ofReal, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- The weighted observation Gram matrix $F = Q^* W^T W Q$ is Hermitian. -/
theorem isHermitian_weightedObsGram [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) : (weightedObsGram Q W).IsHermitian := by
  rw [weightedObsGram_eq_conjTranspose_mul_self]; exact isHermitian_conjTranspose_mul_self _

/-- The weighted observation Gram matrix $F = Q^* W^T W Q$ is positive semidefinite. -/
theorem posSemidef_weightedObsGram [Finite UIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) : (weightedObsGram Q W).PosSemidef := by
  rw [weightedObsGram_eq_conjTranspose_mul_self]; exact posSemidef_conjTranspose_mul_self _

/-- Regularized Gauss–Newton Hessian matrix $H = J^* W^T W J + L$. -/
def reducedHessian [Fintype DIdx] (J : Matrix DIdx SIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    (L : Matrix SIdx SIdx ℂ) : Matrix SIdx SIdx ℂ :=
  Jᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal) * J + L

/-- Definitional unfolding of `reducedHessian`. -/
theorem reducedHessian_def [Fintype DIdx] (J : Matrix DIdx SIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    (L : Matrix SIdx SIdx ℂ) :
    reducedHessian J W L = Jᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal) * J + L := by rfl

/-- Factorization of the data-misfit term in `reducedHessian` as `(W_ℂ * J)ᴴ * (W_ℂ * J)`. -/
theorem reducedHessian_eq_conjTranspose_mul_self_add [Fintype DIdx]
    (J : Matrix DIdx SIdx ℂ) (W : Matrix DIdx DIdx ℝ) (L : Matrix SIdx SIdx ℂ) :
    reducedHessian J W L = (W.map Complex.ofReal * J)ᴴ * (W.map Complex.ofReal * J) + L := by
  rw [reducedHessian, conjTranspose_mul, conjTranspose_map_ofReal, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- Substituting $J = Q A^{-1} P$ expresses `reducedHessian` in Schur-complement form
$P^* (A^*)^{-1} F A^{-1} P + L$ with $F = Q^* W^T W Q$. -/
theorem reducedHessian_jacobianMatrix_eq [Fintype UIdx] [DecidableEq UIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ)
    (W : Matrix DIdx DIdx ℝ) (L : Matrix SIdx SIdx ℂ) :
    reducedHessian (jacobianMatrix Q A P) W L =
      Pᴴ * (Aᴴ)⁻¹ * weightedObsGram Q W * A⁻¹ * P + L := by
  simp only [reducedHessian, jacobianMatrix, weightedObsGram, conjTranspose_mul,
    conjTranspose_nonsing_inv, Matrix.mul_assoc]

/-- Repaired normal-equation right-hand side vector $g = J^* W^T W r - L s_n$. -/
def reducedRhs [Fintype SIdx] [Fintype DIdx] (J : Matrix DIdx SIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    (L : Matrix SIdx SIdx ℂ) (r : DIdx → ℂ) (s_n : SIdx → ℂ) : SIdx → ℂ :=
  (Jᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r - L *ᵥ s_n

/-- Definitional unfolding of `reducedRhs`. -/
theorem reducedRhs_def [Fintype SIdx] [Fintype DIdx]
    (J : Matrix DIdx SIdx ℂ) (W : Matrix DIdx DIdx ℝ) (L : Matrix SIdx SIdx ℂ)
    (r : DIdx → ℂ) (s_n : SIdx → ℂ) :
    reducedRhs J W L r s_n =
      (Jᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r - L *ᵥ s_n := by rfl

/-- Substituting $J = Q A^{-1} P$ into `reducedRhs` yields
$P^* (A^*)^{-1} Q^* W^T W r - L s_n$. -/
theorem reducedRhs_jacobianMatrix_eq [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ)
    (W : Matrix DIdx DIdx ℝ) (L : Matrix SIdx SIdx ℂ) (r : DIdx → ℂ) (s_n : SIdx → ℂ) :
    reducedRhs (jacobianMatrix Q A P) W L r s_n =
      (Pᴴ * (Aᴴ)⁻¹ * Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r - L *ᵥ s_n := by
  simp only [reducedRhs, jacobianMatrix, conjTranspose_mul, conjTranspose_nonsing_inv,
    Matrix.mul_assoc]

/-- For unit weights $W = I$, `reducedRhs` simplifies to $J^* r - L s_n$. -/
@[simp, grind =]
theorem reducedRhs_one_weight [Fintype SIdx] [Fintype DIdx] [DecidableEq DIdx]
    (J : Matrix DIdx SIdx ℂ) (L : Matrix SIdx SIdx ℂ) (r : DIdx → ℂ) (s_n : SIdx → ℂ) :
    reducedRhs J 1 L r s_n = Jᴴ *ᵥ r - L *ᵥ s_n := by
  have h1 : ((1 : Matrix DIdx DIdx ℝ).map Complex.ofReal) = 1 :=
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  rw [reducedRhs, transpose_one, h1, Matrix.mul_one, Matrix.mul_one]

/-- Exact second-order Taylor perturbation identity for `reducedObjective` around any `δs`. -/
theorem reducedObjective_add [Fintype UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (G : Matrix UIdx SIdx ℂ)
    (r : DIdx → ℂ) (ε : ℝ) (s_n δs h : SIdx → ℂ) :
    reducedObjective W Q G r ε s_n (δs + h) =
      reducedObjective W Q G r ε s_n δs +
        (star h ⬝ᵥ (reducedHessian (Q * G) W (regMatrix SIdx ε) *ᵥ δs -
          reducedRhs (Q * G) W (regMatrix SIdx ε) r s_n)).re +
        ((1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ ((Q * G) *ᵥ h)) ^ 2 +
          (ε / 2) * l2Norm h ^ 2) := by
  rw [reducedObjective, reducedObjective]
  set Wc : Matrix DIdx DIdx ℂ := W.map Complex.ofReal
  set J : Matrix DIdx SIdx ℂ := Q * G
  have hmis : Wc *ᵥ (r - J *ᵥ (δs + h)) = Wc *ᵥ (r - J *ᵥ δs) - (Wc * J) *ᵥ h := by
    rw [mulVec_add, sub_add_eq_sub_sub, mulVec_sub, mulVec_mulVec]
  have hreg : s_n + (δs + h) = (s_n + δs) + h := (add_assoc s_n δs h).symm
  have hlin₁ :
      (star ((Wc * J) *ᵥ h) ⬝ᵥ (Wc *ᵥ (r - J *ᵥ δs))).re =
        (star h ⬝ᵥ (((Jᴴ * (Wᵀ.map Complex.ofReal) * Wc) *ᵥ r) -
          ((Jᴴ * (Wᵀ.map Complex.ofReal) * Wc * J) *ᵥ δs))).re := by
    rw [re_star_mulVec_dotProduct]
    congr 2
    have hWc : Wcᴴ = Wᵀ.map Complex.ofReal := conjTranspose_map_ofReal W
    simp only [conjTranspose_mul, hWc, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
  have hlin₂ :
      ε * (star h ⬝ᵥ (s_n + δs)).re =
        (star h ⬝ᵥ (regMatrix SIdx ε *ᵥ s_n + regMatrix SIdx ε *ᵥ δs)).re := by
    rw [regMatrix_mulVec, regMatrix_mulVec, ← smul_add, dotProduct_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hgrad :
      reducedHessian J W (regMatrix SIdx ε) *ᵥ δs - reducedRhs J W (regMatrix SIdx ε) r s_n =
        ((Jᴴ * (Wᵀ.map Complex.ofReal) * Wc * J) *ᵥ δs + regMatrix SIdx ε *ᵥ δs) -
          ((Jᴴ * (Wᵀ.map Complex.ofReal) * Wc) *ᵥ r - regMatrix SIdx ε *ᵥ s_n) := by
    rw [reducedHessian, add_mulVec, reducedRhs]
  rw [hmis, hreg, l2Norm_sub_sq, l2Norm_add_sq, hlin₁, ← mulVec_mulVec h Wc J, hgrad]
  simp only [dotProduct_sub, dotProduct_add, Complex.sub_re, Complex.add_re] at hlin₂ ⊢
  linarith [hlin₂]

/-- For `0 ≤ ε`, a parameter update `δs` globally minimizes `reducedObjective` if and only if it
solves the repaired normal system $H \delta s = g$. -/
theorem isGlobalMin_reducedObjective_iff_normalSystem
    [Fintype UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    {W : Matrix DIdx DIdx ℝ} {Q : Matrix DIdx UIdx ℂ} {G : Matrix UIdx SIdx ℂ}
    {r : DIdx → ℂ} {ε : ℝ} (hε : 0 ≤ ε) {s_n δs : SIdx → ℂ} :
    (∀ v, reducedObjective W Q G r ε s_n δs ≤ reducedObjective W Q G r ε s_n v) ↔
      reducedHessian (Q * G) W (regMatrix SIdx ε) *ᵥ δs =
        reducedRhs (Q * G) W (regMatrix SIdx ε) r s_n := by
  let g := reducedHessian (Q * G) W (regMatrix SIdx ε) *ᵥ δs -
    reducedRhs (Q * G) W (regMatrix SIdx ε) r s_n
  refine ⟨fun hmin ↦ sub_eq_zero.mp ?_, fun heq v ↦ ?_⟩
  · let C : ℝ := (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ ((Q * G) *ᵥ g)) ^ 2 +
      (ε / 2) * l2Norm g ^ 2
    refine eq_zero_of_quadratic_nonneg (by positivity : 0 ≤ C) fun t ↦ ?_
    have hle := hmin (δs + ((-t : ℝ) : ℂ) • g)
    rw [reducedObjective_add] at hle
    have hlin : (star (((-t : ℝ) : ℂ) • g) ⬝ᵥ g).re = -t * l2Norm g ^ 2 := by
      rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← l2Norm_sq_eq_re_star_dotProduct]
    have hq₁ : l2Norm ((W.map Complex.ofReal) *ᵥ ((Q * G) *ᵥ (((-t : ℝ) : ℂ) • g))) ^ 2 =
        t ^ 2 * l2Norm ((W.map Complex.ofReal) *ᵥ ((Q * G) *ᵥ g)) ^ 2 := by
      rw [mulVec_smul, mulVec_smul, l2Norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, neg_sq]
    have hq₂ : l2Norm (((-t : ℝ) : ℂ) • g) ^ 2 = t ^ 2 * l2Norm g ^ 2 := by
      rw [l2Norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    change reducedObjective W Q G r ε s_n δs ≤
      reducedObjective W Q G r ε s_n δs + (star (((-t : ℝ) : ℂ) • g) ⬝ᵥ g).re + _ at hle
    rw [hlin, hq₁, hq₂] at hle; dsimp [C]; linarith
  · have hsub : δs + (v - δs) = v := add_sub_cancel δs v
    rw [← hsub, reducedObjective_add, heq, sub_self, dotProduct_zero, Complex.zero_re, add_zero]
    have hq : 0 ≤ (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ ((Q * G) *ᵥ (v - δs))) ^ 2 +
      (ε / 2) * l2Norm (v - δs) ^ 2 := by positivity
    linarith

/-- If `L` is Hermitian, then `reducedHessian J W L` is Hermitian. -/
theorem isHermitian_reducedHessian [Fintype DIdx] (J : Matrix DIdx SIdx ℂ)
    (W : Matrix DIdx DIdx ℝ) {L : Matrix SIdx SIdx ℂ} (hL : L.IsHermitian) :
    (reducedHessian J W L).IsHermitian := by
  rw [reducedHessian_eq_conjTranspose_mul_self_add]
  exact (isHermitian_conjTranspose_mul_self _).add hL

/-- If `L` is positive semidefinite, then `reducedHessian J W L` is positive semidefinite. -/
theorem posSemidef_reducedHessian [Finite SIdx] [Fintype DIdx] (J : Matrix DIdx SIdx ℂ)
    (W : Matrix DIdx DIdx ℝ) {L : Matrix SIdx SIdx ℂ} (hL : L.PosSemidef) :
    (reducedHessian J W L).PosSemidef := by
  rw [reducedHessian_eq_conjTranspose_mul_self_add]
  exact (posSemidef_conjTranspose_mul_self _).add hL

/-- For any `0 < ε`, `reducedHessian J W (regMatrix SIdx ε)` is positive definite. -/
theorem posDef_reducedHessian_of_pos [Finite SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (J : Matrix DIdx SIdx ℂ) (W : Matrix DIdx DIdx ℝ) {ε : ℝ} (hε : 0 < ε) :
    (reducedHessian J W (regMatrix SIdx ε)).PosDef := by
  rw [reducedHessian_eq_conjTranspose_mul_self_add]
  exact Matrix.PosDef.posSemidef_add (posSemidef_conjTranspose_mul_self _) (posDef_regMatrix hε)

/-- For any `0 < ε`, the regularized Gauss–Newton Hessian is invertible. -/
theorem isUnit_reducedHessian_of_pos [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (J : Matrix DIdx SIdx ℂ) (W : Matrix DIdx DIdx ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsUnit (reducedHessian J W (regMatrix SIdx ε)) :=
  (posDef_reducedHessian_of_pos J W hε).isUnit

/-- For any `0 < ε`, the reduced normal system $H \delta s = g$ admits a unique solution `δs`. -/
theorem existsUnique_reducedNormalSystem_of_pos [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (J : Matrix DIdx SIdx ℂ) (W : Matrix DIdx DIdx ℝ) (r : DIdx → ℂ) (s_n : SIdx → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃! δs : SIdx → ℂ,
      reducedHessian J W (regMatrix SIdx ε) *ᵥ δs =
        reducedRhs J W (regMatrix SIdx ε) r s_n := by
  set H := reducedHessian J W (regMatrix SIdx ε)
  set g := reducedRhs J W (regMatrix SIdx ε) r s_n
  have hH : H.PosDef := posDef_reducedHessian_of_pos J W hε
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  refine ⟨H⁻¹ *ᵥ g, ?_, fun v hv ↦ ?_⟩
  · dsimp only; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  · dsimp only at hv; apply hH.mulVec_injective
    rw [hv, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]

/-- For `0 < ε`, the solution `δs` of the normal system is the strict global minimizer of
`reducedObjective`. -/
theorem isStrictGlobalMin_reducedObjective_of_pos
    [Fintype UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    {W : Matrix DIdx DIdx ℝ} {Q : Matrix DIdx UIdx ℂ} {G : Matrix UIdx SIdx ℂ}
    {r : DIdx → ℂ} {ε : ℝ} (hε : 0 < ε) {s_n δs : SIdx → ℂ}
    (hnorm : reducedHessian (Q * G) W (regMatrix SIdx ε) *ᵥ δs =
      reducedRhs (Q * G) W (regMatrix SIdx ε) r s_n)
    {v : SIdx → ℂ} (hv : v ≠ δs) :
    reducedObjective W Q G r ε s_n δs < reducedObjective W Q G r ε s_n v := by
  have hsub : δs + (v - δs) = v := add_sub_cancel δs v
  have hpos : 0 < l2Norm (v - δs) ^ 2 := sq_pos_of_pos (l2Norm_pos_iff.mpr (sub_ne_zero.mpr hv))
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ ((Q * G) *ᵥ (v - δs))) ^ 2 :=
    by positivity
  rw [← hsub, reducedObjective_add, hnorm, sub_self, dotProduct_zero, Complex.zero_re, add_zero]
  nlinarith

end ReducedSpace

/-! ### 3. Multi-Source Sum Decomposition of the Normal Equations -/

section MultiSource

variable {KIdx SIdx : Type*} [Fintype KIdx] [DecidableEq KIdx]
variable {U D : KIdx → Type*} [∀ k, Fintype (U k)] [∀ k, DecidableEq (U k)] [∀ k, Fintype (D k)]

omit [∀ k, Fintype (D k)] in
private theorem blockDiagonal'_inv_of_isUnit (A_k : ∀ k, Matrix (U k) (U k) ℂ)
    (hA : ∀ k, IsUnit (A_k k)) :
    (Matrix.blockDiagonal' A_k)⁻¹ = Matrix.blockDiagonal' (fun k ↦ (A_k k)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [← Matrix.blockDiagonal'_mul]
  have hmul : (fun k ↦ (A_k k)⁻¹ * A_k k) = 1 := by
    ext k i j
    rw [Matrix.nonsing_inv_mul _ ((A_k k).isUnit_iff_isUnit_det.mp (hA k)), Pi.one_apply]
  rw [hmul, Matrix.blockDiagonal'_one]

omit [∀ k, Fintype (D k)] in
private theorem jacobianMatrix_multiSource_apply
    (Q_k : ∀ k, Matrix (D k) (U k) ℂ) (A_k : ∀ k, Matrix (U k) (U k) ℂ)
    (P_k : ∀ k, Matrix (U k) SIdx ℂ) (hA : ∀ k, IsUnit (A_k k)) (k : KIdx) (j : D k) (s : SIdx) :
    jacobianMatrix (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' A_k)
        (Matrix.of fun ku s' ↦ P_k ku.1 ku.2 s') ⟨k, j⟩ s =
      jacobianMatrix (Q_k k) (A_k k) (P_k k) j s := by
  rw [jacobianMatrix, blockDiagonal'_inv_of_isUnit A_k hA, ← Matrix.blockDiagonal'_mul]
  simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.of_apply]
  rw [Finset.sum_eq_single k]
  · simp only [Matrix.blockDiagonal'_apply_eq, jacobianMatrix, Matrix.mul_apply]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne _ j u hk'.symm, zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private theorem weighted_jacobianMatrix_multiSource_apply
    (Q_k : ∀ k, Matrix (D k) (U k) ℂ) (W_k : ∀ k, Matrix (D k) (D k) ℝ)
    (A_k : ∀ k, Matrix (U k) (U k) ℂ) (P_k : ∀ k, Matrix (U k) SIdx ℂ)
    (hA : ∀ k, IsUnit (A_k k)) (k : KIdx) (j : D k) (s : SIdx) :
    (((Matrix.blockDiagonal' W_k)ᵀ.map Complex.ofReal *
        (Matrix.blockDiagonal' W_k).map Complex.ofReal) *
      jacobianMatrix (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' A_k)
        (Matrix.of fun ku s' ↦ P_k ku.1 ku.2 s')) ⟨k, j⟩ s =
      (((W_k k)ᵀ.map Complex.ofReal * (W_k k).map Complex.ofReal) *
        jacobianMatrix (Q_k k) (A_k k) (P_k k)) j s := by
  rw [Matrix.blockDiagonal'_transpose,
    Matrix.blockDiagonal'_map _ Complex.ofReal Complex.ofReal_zero,
    Matrix.blockDiagonal'_map _ Complex.ofReal Complex.ofReal_zero,
    ← Matrix.blockDiagonal'_mul, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_eq, jacobianMatrix_multiSource_apply Q_k A_k P_k hA k j' s]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    rw [Matrix.blockDiagonal'_apply_ne _ j j' hk'.symm, zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Multi-source decomposition of the regularized Gauss–Newton Hessian across `KIdx` sources. -/
theorem reducedHessian_multiSource_eq_sum
    (Q_k : ∀ k, Matrix (D k) (U k) ℂ) (W_k : ∀ k, Matrix (D k) (D k) ℝ)
    (A_k : ∀ k, Matrix (U k) (U k) ℂ) (P_k : ∀ k, Matrix (U k) SIdx ℂ)
    (L : Matrix SIdx SIdx ℂ) (hA : ∀ k, IsUnit (A_k k)) :
    reducedHessian
        (jacobianMatrix (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' A_k)
          (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s))
        (Matrix.blockDiagonal' W_k) L =
      (∑ k : KIdx,
        (jacobianMatrix (Q_k k) (A_k k) (P_k k))ᴴ * ((W_k k)ᵀ.map Complex.ofReal) *
          ((W_k k).map Complex.ofReal) * jacobianMatrix (Q_k k) (A_k k) (P_k k)) + L := by
  set J_tot := jacobianMatrix (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' A_k)
    (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s)
  set W_tot := Matrix.blockDiagonal' W_k
  rw [reducedHessian]; congr 1; ext s₁ s₂
  have hassoc : J_totᴴ * W_totᵀ.map Complex.ofReal * W_tot.map Complex.ofReal * J_tot =
      J_totᴴ * ((W_totᵀ.map Complex.ofReal * W_tot.map Complex.ofReal) * J_tot) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hassoc_k :
      (jacobianMatrix (Q_k k) (A_k k) (P_k k))ᴴ * ((W_k k)ᵀ.map Complex.ofReal) *
        ((W_k k).map Complex.ofReal) * jacobianMatrix (Q_k k) (A_k k) (P_k k) =
      (jacobianMatrix (Q_k k) (A_k k) (P_k k))ᴴ *
        (((W_k k)ᵀ.map Complex.ofReal * (W_k k).map Complex.ofReal) *
          jacobianMatrix (Q_k k) (A_k k) (P_k k)) := by simp only [Matrix.mul_assoc]
  rw [hassoc_k, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [conjTranspose_apply, conjTranspose_apply]
  dsimp only [J_tot, W_tot]
  rw [jacobianMatrix_multiSource_apply Q_k A_k P_k hA k j s₁,
    weighted_jacobianMatrix_multiSource_apply Q_k W_k A_k P_k hA k j s₂]

/-- Multi-source decomposition of the repaired normal-equation right-hand side across `KIdx`
independent seismic sources. -/
theorem reducedRhs_multiSource_eq_sum [Fintype SIdx]
    (Q_k : ∀ k, Matrix (D k) (U k) ℂ) (W_k : ∀ k, Matrix (D k) (D k) ℝ)
    (A_k : ∀ k, Matrix (U k) (U k) ℂ) (P_k : ∀ k, Matrix (U k) SIdx ℂ)
    (L : Matrix SIdx SIdx ℂ) (r : (Σ k, D k) → ℂ) (s_n : SIdx → ℂ) (hA : ∀ k, IsUnit (A_k k)) :
    reducedRhs
        (jacobianMatrix (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' A_k)
          (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s))
        (Matrix.blockDiagonal' W_k) L r s_n =
      (∑ k : KIdx,
        ((jacobianMatrix (Q_k k) (A_k k) (P_k k))ᴴ * ((W_k k)ᵀ.map Complex.ofReal) *
          ((W_k k).map Complex.ofReal)) *ᵥ (fun j ↦ r ⟨k, j⟩)) - L *ᵥ s_n := by
  rw [reducedRhs]; congr 1; ext s
  simp only [Finset.sum_apply, mulVec, dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Matrix.mul_assoc, Matrix.blockDiagonal'_transpose,
    Matrix.blockDiagonal'_map _ Complex.ofReal Complex.ofReal_zero,
    Matrix.blockDiagonal'_map _ Complex.ofReal Complex.ofReal_zero,
    ← Matrix.blockDiagonal'_mul, Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
  · rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [conjTranspose_apply, conjTranspose_apply,
      jacobianMatrix_multiSource_apply Q_k A_k P_k hA k j' s, Matrix.blockDiagonal'_apply_eq]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j' _ ↦ by rw [Matrix.blockDiagonal'_apply_ne _ j' j hk', mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

end MultiSource

/-! ### 4. Full-Space Gauss–Newton Inversion and KKT Saddle-Point Formulation -/

section FullSpace

variable {UIdx SIdx DIdx : Type*}

private theorem mulVec_eq_iff_eq_inv_mulVec [Fintype UIdx] [DecidableEq UIdx]
    {A : Matrix UIdx UIdx ℂ} (hA : IsUnit A) {u v : UIdx → ℂ} :
    A *ᵥ u = v ↔ u = A⁻¹ *ᵥ v := by
  have hdet : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  exact ⟨fun h ↦ by rw [← h, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec],
    fun h ↦ by rw [h, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]⟩

private theorem isUnit_conjTranspose_of_isUnit [Fintype UIdx] [DecidableEq UIdx]
    {A : Matrix UIdx UIdx ℂ} (hA : IsUnit A) : IsUnit Aᴴ := by
  rw [isUnit_iff_isUnit_det, det_conjTranspose]; exact (A.isUnit_iff_isUnit_det.mp hA).star

private theorem mulVec_injective_iff_ker_zero {I J : Type*} [Fintype J] (M : Matrix I J ℂ) :
    Function.Injective M.mulVec ↔ ∀ v, M *ᵥ v = 0 → v = 0 :=
  ⟨fun hinj v hv ↦ hinj (by rw [hv, mulVec_zero]),
    fun hker x y hxy ↦ sub_eq_zero.mp (hker (x - y) (by rw [mulVec_sub, hxy, sub_self]))⟩

/-- Full-space PDE-constrained Gauss–Newton objective
$\Psi(\delta u, \delta s) = \frac{1}{2}\|W(r - Q \delta u)\|_2^2
+ \frac{\varepsilon}{2}\|s_n + \delta s\|_2^2$. -/
noncomputable def fullSpaceObjective [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (r : DIdx → ℂ) (ε : ℝ)
    (s_n : SIdx → ℂ) (δu : UIdx → ℂ) (δs : SIdx → ℂ) : ℝ :=
  (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - Q *ᵥ δu)) ^ 2 +
    (ε / 2) * l2Norm (s_n + δs) ^ 2

/-- Definitional unfolding of `fullSpaceObjective`. -/
theorem fullSpaceObjective_def [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (r : DIdx → ℂ) (ε : ℝ)
    (s_n : SIdx → ℂ) (δu : UIdx → ℂ) (δs : SIdx → ℂ) :
    fullSpaceObjective W Q r ε s_n δu δs =
      (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - Q *ᵥ δu)) ^ 2 +
        (ε / 2) * l2Norm (s_n + δs) ^ 2 := by rfl

/-- For `0 ≤ ε`, the full-space objective $\Psi(\delta u, \delta s)$ is nonnegative. -/
theorem fullSpaceObjective_nonneg [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (r : DIdx → ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    (s_n : SIdx → ℂ) (δu : UIdx → ℂ) (δs : SIdx → ℂ) :
    0 ≤ fullSpaceObjective W Q r ε s_n δu δs := by rw [fullSpaceObjective]; positivity

/-- Lower bound on `fullSpaceObjective` by $\frac{\varepsilon}{2}\|s_n + \delta s\|_2^2$. -/
theorem reg_le_fullSpaceObjective [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (r : DIdx → ℂ) (ε : ℝ)
    (s_n : SIdx → ℂ) (δu : UIdx → ℂ) (δs : SIdx → ℂ) :
    (ε / 2) * l2Norm (s_n + δs) ^ 2 ≤ fullSpaceObjective W Q r ε s_n δu δs := by
  rw [fullSpaceObjective]
  have hmis : 0 ≤ (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (r - Q *ᵥ δu)) ^ 2 := by
    positivity
  linarith

/-- Restricting `fullSpaceObjective` to `(A⁻¹ * P) *ᵥ δs` recovers `reducedObjective`. -/
@[simp, grind =]
theorem fullSpaceObjective_restrict_eq_reducedObjective
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) (ε : ℝ) (s_n δs : SIdx → ℂ) :
    fullSpaceObjective W Q r ε s_n ((A⁻¹ * P) *ᵥ δs) δs =
      reducedObjective W Q (A⁻¹ * P) r ε s_n δs := by
  rw [fullSpaceObjective, reducedObjective, mulVec_mulVec]

/-- Equivalence between constrained minimization of `fullSpaceObjective` subject to $A \delta u =
P \delta s$ and unconstrained minimization of `reducedObjective`. -/
theorem isConstrainedMin_fullSpaceObjective_iff
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    {W : Matrix DIdx DIdx ℝ} {Q : Matrix DIdx UIdx ℂ} {A : Matrix UIdx UIdx ℂ}
    {P : Matrix UIdx SIdx ℂ} {r : DIdx → ℂ} {ε : ℝ} {s_n : SIdx → ℂ}
    {δu : UIdx → ℂ} {δs : SIdx → ℂ} (hA : IsUnit A) :
    (A *ᵥ δu = P *ᵥ δs ∧
      ∀ u' s', A *ᵥ u' = P *ᵥ s' →
        fullSpaceObjective W Q r ε s_n δu δs ≤ fullSpaceObjective W Q r ε s_n u' s') ↔
      (δu = A⁻¹ *ᵥ (P *ᵥ δs) ∧
        ∀ s', reducedObjective W Q (A⁻¹ * P) r ε s_n δs ≤
          reducedObjective W Q (A⁻¹ * P) r ε s_n s') := by
  rw [mulVec_eq_iff_eq_inv_mulVec hA]
  refine and_congr_right fun hδu ↦ ⟨fun hmin s' ↦ ?_, fun hmin u' s' hu' ↦ ?_⟩
  · have hfeas : A *ᵥ ((A⁻¹ * P) *ᵥ s') = P *ᵥ s' := by
      rw [← mulVec_mulVec]; exact (mulVec_eq_iff_eq_inv_mulVec hA).mpr rfl
    have hle := hmin ((A⁻¹ * P) *ᵥ s') s' hfeas
    rwa [hδu, mulVec_mulVec, fullSpaceObjective_restrict_eq_reducedObjective,
      fullSpaceObjective_restrict_eq_reducedObjective] at hle
  · have hu'_eq : u' = (A⁻¹ * P) *ᵥ s' := by
      rw [← mulVec_mulVec]; exact (mulVec_eq_iff_eq_inv_mulVec hA).mp hu'
    rw [hδu, hu'_eq, mulVec_mulVec, fullSpaceObjective_restrict_eq_reducedObjective,
      fullSpaceObjective_restrict_eq_reducedObjective]
    exact hmin s'

/-- For invertible `A` and `0 < ε`, the PDE-constrained full-space optimization problem admits a
unique optimal state-control pair `(δu, δs)`. -/
theorem existsUnique_constrainedMin_fullSpaceObjective
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) {A : Matrix UIdx UIdx ℂ}
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) {ε : ℝ} (s_n : SIdx → ℂ)
    (hA : IsUnit A) (hε : 0 < ε) :
    ∃! p : (UIdx → ℂ) × (SIdx → ℂ),
      A *ᵥ p.1 = P *ᵥ p.2 ∧
        ∀ u' s', A *ᵥ u' = P *ᵥ s' →
          fullSpaceObjective W Q r ε s_n p.1 p.2 ≤ fullSpaceObjective W Q r ε s_n u' s' := by
  classical
  obtain ⟨δs, hδs, huniq⟩ := existsUnique_reducedNormalSystem_of_pos (Q * (A⁻¹ * P)) W r s_n hε
  refine ⟨(A⁻¹ *ᵥ (P *ᵥ δs), δs), ?_, ?_⟩
  · dsimp only; rw [isConstrainedMin_fullSpaceObjective_iff hA]
    exact ⟨rfl, (isGlobalMin_reducedObjective_iff_normalSystem hε.le).mpr hδs⟩
  · rintro ⟨u', s'⟩ h'; dsimp only at h'; rw [isConstrainedMin_fullSpaceObjective_iff hA] at h'
    have hs' : s' = δs := huniq s' ((isGlobalMin_reducedObjective_iff_normalSystem hε.le).mp h'.2)
    ext1; · rw [h'.1, hs']
    · exact hs'

/-- Complex-valued full-space Lagrangian
$\mathcal{L}_{\mathbb{C}}(\delta u, \delta s, \lambda) =
\Psi(\delta u, \delta s) + \lambda^*(A \delta u - P \delta s)$. -/
noncomputable def fullSpaceLagrangianComplex [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) (ε : ℝ) (s_n : SIdx → ℂ)
    (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ) : ℂ :=
  (fullSpaceObjective W Q r ε s_n δu δs : ℂ) + star lam ⬝ᵥ (A *ᵥ δu - P *ᵥ δs)

/-- Definitional unfolding of `fullSpaceLagrangianComplex`. -/
theorem fullSpaceLagrangianComplex_def [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) (ε : ℝ) (s_n : SIdx → ℂ)
    (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ) :
    fullSpaceLagrangianComplex W Q A P r ε s_n δu δs lam =
      (fullSpaceObjective W Q r ε s_n δu δs : ℂ) + star lam ⬝ᵥ (A *ᵥ δu - P *ᵥ δs) := by rfl

/-- Real-valued full-space Lagrangian
$\mathcal{L}(\delta u, \delta s, \lambda) =
\Psi(\delta u, \delta s) + \mathrm{Re}(\lambda^*(A \delta u - P \delta s))$. -/
noncomputable def fullSpaceLagrangian [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) (ε : ℝ) (s_n : SIdx → ℂ)
    (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ) : ℝ :=
  fullSpaceObjective W Q r ε s_n δu δs + (star lam ⬝ᵥ (A *ᵥ δu - P *ᵥ δs)).re

/-- Definitional unfolding of `fullSpaceLagrangian`. -/
theorem fullSpaceLagrangian_def [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) (ε : ℝ) (s_n : SIdx → ℂ)
    (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ) :
    fullSpaceLagrangian W Q A P r ε s_n δu δs lam =
      fullSpaceObjective W Q r ε s_n δu δs + (star lam ⬝ᵥ (A *ᵥ δu - P *ᵥ δs)).re := by rfl

/-- The real part of `fullSpaceLagrangianComplex` equals `fullSpaceLagrangian`. -/
@[simp, grind =]
theorem re_fullSpaceLagrangianComplex [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) (ε : ℝ) (s_n : SIdx → ℂ)
    (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ) :
    (fullSpaceLagrangianComplex W Q A P r ε s_n δu δs lam).re =
      fullSpaceLagrangian W Q A P r ε s_n δu δs lam := by
  rw [fullSpaceLagrangianComplex, fullSpaceLagrangian, Complex.add_re, Complex.ofReal_re]

/-- Full-space $3 \times 3$ block KKT matrix
$\mathcal{M} = \begin{bmatrix} F & 0 & A^* \\ 0 & L & -P^* \\ A & -P & 0 \end{bmatrix}$
constructed via `Matrix.fromBlocks3` on `(UIdx ⊕ SIdx) ⊕ UIdx`. -/
def kktMatrix (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    Matrix ((UIdx ⊕ SIdx) ⊕ UIdx) ((UIdx ⊕ SIdx) ⊕ UIdx) ℂ :=
  Matrix.fromBlocks3 F 0 Aᴴ 0 L (-Pᴴ) A (-P) 0

/-- Definitional unfolding of `kktMatrix`. -/
theorem kktMatrix_def (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) :
    kktMatrix F L A P = Matrix.fromBlocks3 F 0 Aᴴ 0 L (-Pᴴ) A (-P) 0 := by rfl

/-- Block matrix-vector product of `kktMatrix` with `Matrix.vec3 δu δs lam`. -/
@[simp, grind =]
theorem kktMatrix_mulVec_vec3 [Fintype UIdx] [Fintype SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ) :
    kktMatrix F L A P *ᵥ Matrix.vec3 δu δs lam =
      Matrix.vec3 (F *ᵥ δu + Aᴴ *ᵥ lam) (L *ᵥ δs - Pᴴ *ᵥ lam) (A *ᵥ δu - P *ᵥ δs) := by
  rw [kktMatrix, Matrix.fromBlocks3_mulVec_vec3]
  simp only [zero_mulVec, neg_mulVec, add_zero, zero_add, sub_eq_add_neg]

/-- Right-hand side 3-block vector $b = [Q^* W^T W r,\; -L s_n,\; 0]^T$ of the KKT system. -/
def kktRhs [Fintype SIdx] [Fintype DIdx] (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    (L : Matrix SIdx SIdx ℂ) (r : DIdx → ℂ) (s_n : SIdx → ℂ) : (UIdx ⊕ SIdx) ⊕ UIdx → ℂ :=
  Matrix.vec3 ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r) (-L *ᵥ s_n) 0

/-- Definitional unfolding of `kktRhs`. -/
theorem kktRhs_def [Fintype SIdx] [Fintype DIdx] (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    (L : Matrix SIdx SIdx ℂ) (r : DIdx → ℂ) (s_n : SIdx → ℂ) :
    kktRhs Q W L r s_n =
      Matrix.vec3 ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r)
        (-L *ᵥ s_n) 0 := by rfl

/-- Componentwise equivalence between the $3 \times 3$ block KKT equation $\mathcal{M} \xi = b$
and the three first-order optimality conditions for state, control, and adjoint variables. -/
theorem kktMatrix_mulVec_vec3_eq_kktRhs_iff [Fintype UIdx] [Fintype SIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) (L : Matrix SIdx SIdx ℂ)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ)
    (r : DIdx → ℂ) (s_n : SIdx → ℂ) (δu : UIdx → ℂ) (δs : SIdx → ℂ) (lam : UIdx → ℂ) :
    kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam = kktRhs Q W L r s_n ↔
      -(Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ (r - Q *ᵥ δu) +
          Aᴴ *ᵥ lam = 0 ∧
        L *ᵥ (s_n + δs) - Pᴴ *ᵥ lam = 0 ∧
        A *ᵥ δu - P *ᵥ δs = 0 := by
  rw [kktMatrix_mulVec_vec3, kktRhs, Matrix.vec3_ext_iff]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · rw [weightedObsGram, neg_mulVec, mulVec_sub, mulVec_mulVec]
    simp only [Matrix.mul_assoc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext i <;>
      (have hi := congrFun h i
       simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
       linear_combination hi)
  · rw [mulVec_add, neg_mulVec]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> ext j <;>
      (have hj := congrFun h j
       simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢
       linear_combination hj)

/-- Exact primal perturbation expansion of `fullSpaceLagrangian` at fixed multiplier `lam`. -/
theorem fullSpaceLagrangian_add_primal
    [Fintype UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (W : Matrix DIdx DIdx ℝ) (Q : Matrix DIdx UIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) (ε : ℝ) (s_n : SIdx → ℂ)
    (δu h_u : UIdx → ℂ) (δs h_s : SIdx → ℂ) (lam : UIdx → ℂ) :
    fullSpaceLagrangian W Q A P r ε s_n (δu + h_u) (δs + h_s) lam =
      fullSpaceLagrangian W Q A P r ε s_n δu δs lam +
        (star h_u ⬝ᵥ (-(Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ (r - Q *ᵥ δu) +
          Aᴴ *ᵥ lam)).re +
        (star h_s ⬝ᵥ (regMatrix SIdx ε *ᵥ (s_n + δs) - Pᴴ *ᵥ lam)).re +
        ((1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (Q *ᵥ h_u)) ^ 2 +
          (ε / 2) * l2Norm h_s ^ 2) := by
  rw [fullSpaceLagrangian, fullSpaceLagrangian, fullSpaceObjective, fullSpaceObjective]
  set Wc : Matrix DIdx DIdx ℂ := W.map Complex.ofReal
  have hmis : Wc *ᵥ (r - Q *ᵥ (δu + h_u)) = Wc *ᵥ (r - Q *ᵥ δu) - (Wc * Q) *ᵥ h_u := by
    rw [mulVec_add, sub_add_eq_sub_sub, mulVec_sub, mulVec_mulVec]
  have hreg : s_n + (δs + h_s) = (s_n + δs) + h_s := (add_assoc s_n δs h_s).symm
  have hcon : A *ᵥ (δu + h_u) - P *ᵥ (δs + h_s) =
      (A *ᵥ δu - P *ᵥ δs) + (A *ᵥ h_u - P *ᵥ h_s) := by rw [mulVec_add, mulVec_add]; abel
  have hlin_u :
      -(star ((Wc * Q) *ᵥ h_u) ⬝ᵥ (Wc *ᵥ (r - Q *ᵥ δu))).re + (star lam ⬝ᵥ (A *ᵥ h_u)).re =
        (star h_u ⬝ᵥ (-(Qᴴ * (Wᵀ.map Complex.ofReal) * Wc) *ᵥ (r - Q *ᵥ δu) + Aᴴ *ᵥ lam)).re := by
    rw [re_star_mulVec_dotProduct (Wc * Q), re_star_dotProduct_mulVec lam A, conjTranspose_mul,
      conjTranspose_map_ofReal, mulVec_mulVec, dotProduct_add, Complex.add_re, neg_mulVec,
      dotProduct_neg, Complex.neg_re, Matrix.mul_assoc]
  have hlin_s :
      ε * (star h_s ⬝ᵥ (s_n + δs)).re - (star lam ⬝ᵥ (P *ᵥ h_s)).re =
        (star h_s ⬝ᵥ (regMatrix SIdx ε *ᵥ (s_n + δs) - Pᴴ *ᵥ lam)).re := by
    rw [re_star_dotProduct_mulVec lam P, regMatrix_mulVec, dotProduct_sub, Complex.sub_re,
      dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hlam_con :
      (star lam ⬝ᵥ ((A *ᵥ δu - P *ᵥ δs) + (A *ᵥ h_u - P *ᵥ h_s))).re =
        (star lam ⬝ᵥ (A *ᵥ δu - P *ᵥ δs)).re +
          (star lam ⬝ᵥ (A *ᵥ h_u)).re - (star lam ⬝ᵥ (P *ᵥ h_s)).re := by
    simp only [dotProduct_add, dotProduct_sub, Complex.add_re, Complex.sub_re]; ring
  rw [hmis, hreg, hcon, l2Norm_sub_sq, l2Norm_add_sq, mulVec_mulVec h_u Wc Q, hlam_con]
  linarith [hlin_u, hlin_s]

/-- Global Lagrangian saddle-point equivalence: for `0 ≤ ε`, `(δu, δs, lam)` is a global
min-max saddle point of `fullSpaceLagrangian` if and only if `Matrix.vec3 δu δs lam` solves the
$3 \times 3$ block KKT system with $L = \varepsilon I$. -/
theorem isSaddlePoint_fullSpaceLagrangian_iff_kkt
    [Fintype UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    {W : Matrix DIdx DIdx ℝ} {Q : Matrix DIdx UIdx ℂ} {A : Matrix UIdx UIdx ℂ}
    {P : Matrix UIdx SIdx ℂ} {r : DIdx → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    {s_n : SIdx → ℂ} {δu : UIdx → ℂ} {δs : SIdx → ℂ} {lam : UIdx → ℂ} :
    ((∀ lam', fullSpaceLagrangian W Q A P r ε s_n δu δs lam' ≤
        fullSpaceLagrangian W Q A P r ε s_n δu δs lam) ∧
      (∀ u' s', fullSpaceLagrangian W Q A P r ε s_n δu δs lam ≤
        fullSpaceLagrangian W Q A P r ε s_n u' s' lam)) ↔
      kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P *ᵥ Matrix.vec3 δu δs lam =
        kktRhs Q W (regMatrix SIdx ε) r s_n := by
  rw [kktMatrix_mulVec_vec3_eq_kktRhs_iff]
  let g_u := -(Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ (r - Q *ᵥ δu) + Aᴴ *ᵥ lam
  let g_s := regMatrix SIdx ε *ᵥ (s_n + δs) - Pᴴ *ᵥ lam
  let c := A *ᵥ δu - P *ᵥ δs
  refine ⟨fun ⟨hmax, hmin⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨hgu, hgs, hc⟩ ↦ ⟨fun lam' ↦ ?_, fun u' s' ↦ ?_⟩⟩
  · let C_u : ℝ := (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (Q *ᵥ g_u)) ^ 2
    refine eq_zero_of_quadratic_nonneg (by positivity : 0 ≤ C_u) fun t ↦ ?_
    have hle := hmin (δu + ((-t : ℝ) : ℂ) • g_u) δs
    have hs0 : δs + (0 : SIdx → ℂ) = δs := add_zero δs
    rw [← hs0, fullSpaceLagrangian_add_primal] at hle; rw [hs0] at hle
    have hlin : (star (((-t : ℝ) : ℂ) • g_u) ⬝ᵥ g_u).re = -t * l2Norm g_u ^ 2 := by
      rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← l2Norm_sq_eq_re_star_dotProduct]
    have hq : l2Norm ((W.map Complex.ofReal) *ᵥ (Q *ᵥ (((-t : ℝ) : ℂ) • g_u))) ^ 2 =
        t ^ 2 * l2Norm ((W.map Complex.ofReal) *ᵥ (Q *ᵥ g_u)) ^ 2 := by
      rw [mulVec_smul, mulVec_smul, l2Norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
        sq_abs, neg_sq]
    change fullSpaceLagrangian W Q A P r ε s_n δu δs lam ≤
      fullSpaceLagrangian W Q A P r ε s_n δu δs lam +
        (star (((-t : ℝ) : ℂ) • g_u) ⬝ᵥ g_u).re + (star (0 : SIdx → ℂ) ⬝ᵥ g_s).re + _ at hle
    simp only [star_zero, zero_dotProduct, Complex.zero_re, l2Norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hle
    rw [hlin, hq] at hle; dsimp [C_u]; linarith
  · let C_s : ℝ := (ε / 2) * l2Norm g_s ^ 2
    refine eq_zero_of_quadratic_nonneg (by positivity : 0 ≤ C_s) fun t ↦ ?_
    have hle := hmin δu (δs + ((-t : ℝ) : ℂ) • g_s)
    have hu0 : δu + (0 : UIdx → ℂ) = δu := add_zero δu
    rw [← hu0, fullSpaceLagrangian_add_primal] at hle; rw [hu0] at hle
    have hlin : (star (((-t : ℝ) : ℂ) • g_s) ⬝ᵥ g_s).re = -t * l2Norm g_s ^ 2 := by
      rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← l2Norm_sq_eq_re_star_dotProduct]
    have hq : l2Norm (((-t : ℝ) : ℂ) • g_s) ^ 2 = t ^ 2 * l2Norm g_s ^ 2 := by
      rw [l2Norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    change fullSpaceLagrangian W Q A P r ε s_n δu δs lam ≤
      fullSpaceLagrangian W Q A P r ε s_n δu δs lam + (star (0 : UIdx → ℂ) ⬝ᵥ g_u).re +
        (star (((-t : ℝ) : ℂ) • g_s) ⬝ᵥ g_s).re + _ at hle
    simp only [star_zero, zero_dotProduct, Complex.zero_re, mulVec_zero, l2Norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hle
    rw [hlin, hq] at hle; dsimp [C_s]; linarith
  · have hle := hmax (lam + c)
    rw [fullSpaceLagrangian, fullSpaceLagrangian, star_add, add_dotProduct, Complex.add_re,
      ← l2Norm_sq_eq_re_star_dotProduct c] at hle
    exact l2Norm_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
  · rw [fullSpaceLagrangian, fullSpaceLagrangian, hc, dotProduct_zero, dotProduct_zero,
      Complex.zero_re, add_zero]
  · have hu : δu + (u' - δu) = u' := add_sub_cancel δu u'
    have hs : δs + (s' - δs) = s' := add_sub_cancel δs s'
    rw [← hu, ← hs, fullSpaceLagrangian_add_primal, hgu, hgs, dotProduct_zero, dotProduct_zero,
      Complex.zero_re, add_zero, add_zero]
    have hq : 0 ≤ (1 / 2 : ℝ) * l2Norm ((W.map Complex.ofReal) *ᵥ (Q *ᵥ (u' - δu))) ^ 2 +
      (ε / 2) * l2Norm (s' - δs) ^ 2 := by positivity
    linarith

/-- Schur-complement elimination equivalence: for invertible `A`, solving the $3 \times 3$ KKT
system is equivalent to eliminating $\delta u = A^{-1} P \delta s$ and
$\lambda = (A^*)^{-1}(Q^* W^T W r - F A^{-1} P \delta s)$ and solving the reduced normal system
$(P^* (A^*)^{-1} F A^{-1} P + L) \delta s = P^* (A^*)^{-1} Q^* W^T W r - L s_n$. -/
theorem kktMatrix_mulVec_vec3_iff_normalSystem
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    {Q : Matrix DIdx UIdx ℂ} {W : Matrix DIdx DIdx ℝ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    {r : DIdx → ℂ} {s_n : SIdx → ℂ} {δu : UIdx → ℂ} {δs : SIdx → ℂ} {lam : UIdx → ℂ}
    (hA : IsUnit A) :
    kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam = kktRhs Q W L r s_n ↔
      δu = A⁻¹ *ᵥ (P *ᵥ δs) ∧
        lam = (Aᴴ)⁻¹ *ᵥ
          ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r -
            weightedObsGram Q W *ᵥ (A⁻¹ *ᵥ (P *ᵥ δs))) ∧
        (Pᴴ * (Aᴴ)⁻¹ * weightedObsGram Q W * A⁻¹ * P + L) *ᵥ δs =
          (Pᴴ * (Aᴴ)⁻¹ * Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r -
            L *ᵥ s_n := by
  have hAh : IsUnit Aᴴ := isUnit_conjTranspose_of_isUnit hA
  rw [kktMatrix_mulVec_vec3, kktRhs, Matrix.vec3_ext_iff]
  have he3 : A *ᵥ δu - P *ᵥ δs = 0 ↔ δu = A⁻¹ *ᵥ (P *ᵥ δs) := by
    rw [sub_eq_zero, mulVec_eq_iff_eq_inv_mulVec hA]
  refine ⟨fun ⟨he1, he2, he3'⟩ ↦ ?_, fun ⟨hδu, hlam, hnorm⟩ ↦ ?_⟩
  · have hδu : δu = A⁻¹ *ᵥ (P *ᵥ δs) := he3.mp he3'
    have hlam' : Aᴴ *ᵥ lam =
        (Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r -
          weightedObsGram Q W *ᵥ (A⁻¹ *ᵥ (P *ᵥ δs)) := by
      rw [← hδu]; exact eq_sub_of_add_eq' he1
    have hlam := (mulVec_eq_iff_eq_inv_mulVec hAh).mp hlam'
    refine ⟨hδu, hlam, ?_⟩
    rw [hlam] at he2
    simp only [add_mulVec, mulVec_sub, neg_mulVec, mulVec_mulVec, Matrix.mul_assoc] at he2 ⊢
    ext j; have hj := congrFun he2 j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hj ⊢
    linear_combination hj
  · refine ⟨?_, ?_, he3.mpr hδu⟩
    · have hlam' := (mulVec_eq_iff_eq_inv_mulVec hAh).mpr hlam
      rw [hδu, hlam']; abel
    · rw [hlam]
      simp only [add_mulVec, mulVec_sub, neg_mulVec, mulVec_mulVec, Matrix.mul_assoc] at hnorm ⊢
      ext j; have hj := congrFun hnorm j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hj ⊢
      linear_combination hj

/-- Rewriting the third condition of `kktMatrix_mulVec_vec3_iff_normalSystem` in terms of
`reducedHessian (jacobianMatrix Q A P) W L` and `reducedRhs (jacobianMatrix Q A P) W L r s_n`. -/
theorem kktMatrix_mulVec_vec3_iff_reducedNormalSystem
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx]
    {Q : Matrix DIdx UIdx ℂ} {W : Matrix DIdx DIdx ℝ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    {r : DIdx → ℂ} {s_n : SIdx → ℂ} {δu : UIdx → ℂ} {δs : SIdx → ℂ} {lam : UIdx → ℂ}
    (hA : IsUnit A) :
    kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam = kktRhs Q W L r s_n ↔
      δu = A⁻¹ *ᵥ (P *ᵥ δs) ∧
        lam = (Aᴴ)⁻¹ *ᵥ
          ((Qᴴ * (Wᵀ.map Complex.ofReal) * (W.map Complex.ofReal)) *ᵥ r -
            weightedObsGram Q W *ᵥ (A⁻¹ *ᵥ (P *ᵥ δs))) ∧
        reducedHessian (jacobianMatrix Q A P) W L *ᵥ δs =
          reducedRhs (jacobianMatrix Q A P) W L r s_n := by
  rw [kktMatrix_mulVec_vec3_iff_normalSystem hA, reducedHessian_jacobianMatrix_eq,
    reducedRhs_jacobianMatrix_eq]

/-- Unweighted ($W = I$) specialization of Schur elimination, matching the unweighted elimination
equations $\lambda = (A^*)^{-1}(Q^* r - Q^* Q A^{-1} P \delta s)$ and
$(P^* (A^*)^{-1} Q^* Q A^{-1} P + L)\delta s = P^* (A^*)^{-1} Q^* r - L s_n$ verbatim. -/
theorem kkt_unweighted_elim_eq
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [Fintype DIdx] [DecidableEq DIdx]
    {Q : Matrix DIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ}
    {r : DIdx → ℂ} {s_n : SIdx → ℂ} {δu : UIdx → ℂ} {δs : SIdx → ℂ} {lam : UIdx → ℂ}
    (hA : IsUnit A) :
    kktMatrix (weightedObsGram Q 1) L A P *ᵥ Matrix.vec3 δu δs lam = kktRhs Q 1 L r s_n ↔
      δu = A⁻¹ *ᵥ (P *ᵥ δs) ∧
        lam = (Aᴴ)⁻¹ *ᵥ (Qᴴ *ᵥ r - (Qᴴ * Q * A⁻¹ * P) *ᵥ δs) ∧
        (Pᴴ * (Aᴴ)⁻¹ * Qᴴ * Q * A⁻¹ * P + L) *ᵥ δs =
          (Pᴴ * (Aᴴ)⁻¹ * Qᴴ) *ᵥ r - L *ᵥ s_n := by
  have h1 : ((1 : Matrix DIdx DIdx ℝ).map Complex.ofReal) = 1 :=
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one
  have hgram : weightedObsGram Q 1 = Qᴴ * Q := by
    rw [weightedObsGram, transpose_one, h1, Matrix.mul_one, Matrix.mul_one]
  rw [kktMatrix_mulVec_vec3_iff_normalSystem hA, hgram, transpose_one, h1]
  simp only [Matrix.mul_one, mulVec_mulVec, Matrix.mul_assoc]

/-- General Schur-complement invertibility criterion for `kktMatrix F L A P` when `A` is a unit. -/
theorem isUnit_kktMatrix_iff_schur
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx]
    {F : Matrix UIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ} (hA : IsUnit A) :
    IsUnit (kktMatrix F L A P) ↔ IsUnit (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L) := by
  have hAh : IsUnit Aᴴ := isUnit_conjTranspose_of_isUnit hA
  rw [← mulVec_injective_iff_isUnit, ← mulVec_injective_iff_isUnit,
    mulVec_injective_iff_ker_zero, mulVec_injective_iff_ker_zero]
  refine ⟨fun hker δs hδs ↦ ?_, fun hker ξ hξ ↦ ?_⟩
  · let δu := A⁻¹ *ᵥ (P *ᵥ δs)
    let lam := -(Aᴴ)⁻¹ *ᵥ (F *ᵥ δu)
    have hvec : kktMatrix F L A P *ᵥ Matrix.vec3 δu δs lam = 0 := by
      rw [kktMatrix_mulVec_vec3, Matrix.vec3_eq_zero_iff]
      refine ⟨?_, ?_, ?_⟩
      · have hlam' : Aᴴ *ᵥ lam = -(F *ᵥ δu) := by
          dsimp [lam]; rw [neg_mulVec, mulVec_neg]
          exact congrArg Neg.neg ((mulVec_eq_iff_eq_inv_mulVec hAh).mpr rfl)
        rw [hlam', add_neg_cancel]
      · dsimp [lam, δu]; rw [neg_mulVec, mulVec_neg, sub_neg_eq_add]
        rw [add_mulVec] at hδs
        simp only [mulVec_mulVec, Matrix.mul_assoc] at hδs ⊢
        rwa [add_comm]
      · rw [sub_eq_zero]; exact (mulVec_eq_iff_eq_inv_mulVec hA).mpr rfl
    exact (Matrix.vec3_eq_zero_iff.mp (hker _ hvec)).2.1
  · let δu : UIdx → ℂ := fun i ↦ ξ (Sum.inl (Sum.inl i))
    let δs : SIdx → ℂ := fun j ↦ ξ (Sum.inl (Sum.inr j))
    let lam : UIdx → ℂ := fun i ↦ ξ (Sum.inr i)
    have hξ_eq : Matrix.vec3 δu δs lam = ξ := Matrix.vec3_surjective ξ
    rw [← hξ_eq, kktMatrix_mulVec_vec3, Matrix.vec3_eq_zero_iff] at hξ
    obtain ⟨he1, he2, he3⟩ := hξ
    have hδu : δu = A⁻¹ *ᵥ (P *ᵥ δs) := (mulVec_eq_iff_eq_inv_mulVec hA).mp (sub_eq_zero.mp he3)
    have hlam : lam = -(Aᴴ)⁻¹ *ᵥ (F *ᵥ δu) := by
      rw [neg_mulVec, ← mulVec_neg]
      exact (mulVec_eq_iff_eq_inv_mulVec hAh).mp (eq_neg_of_add_eq_zero_right he1)
    have hschur : (Pᴴ * (Aᴴ)⁻¹ * F * A⁻¹ * P + L) *ᵥ δs = 0 := by
      rw [hlam, hδu, neg_mulVec, mulVec_neg, sub_neg_eq_add] at he2
      rw [add_mulVec]
      simp only [mulVec_mulVec, Matrix.mul_assoc] at he2 ⊢
      rwa [add_comm]
    have hδs0 : δs = 0 := hker δs hschur
    have hδu0 : δu = 0 := by rw [hδu, hδs0, mulVec_zero, mulVec_zero]
    have hlam0 : lam = 0 := by rw [hlam, hδu0, mulVec_zero, neg_mulVec, mulVec_zero, neg_zero]
    rw [← hξ_eq, hδu0, hδs0, hlam0, Matrix.vec3_zero]

/-- When `A` is invertible, the full-space KKT matrix is invertible if and only if the reduced
Gauss–Newton Hessian `reducedHessian (jacobianMatrix Q A P) W L` is invertible. -/
theorem isUnit_kktMatrix_iff
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    {Q : Matrix DIdx UIdx ℂ} {W : Matrix DIdx DIdx ℝ} {L : Matrix SIdx SIdx ℂ}
    {A : Matrix UIdx UIdx ℂ} {P : Matrix UIdx SIdx ℂ} (hA : IsUnit A) :
    IsUnit (kktMatrix (weightedObsGram Q W) L A P) ↔
      IsUnit (reducedHessian (jacobianMatrix Q A P) W L) := by
  rw [isUnit_kktMatrix_iff_schur hA, reducedHessian_jacobianMatrix_eq]

/-- For invertible `A` and `0 < ε`, the KKT matrix with $L = \varepsilon I$ is invertible. -/
theorem isUnit_kktMatrix_of_pos
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) {A : Matrix UIdx UIdx ℂ}
    (P : Matrix UIdx SIdx ℂ) {ε : ℝ} (hA : IsUnit A) (hε : 0 < ε) :
    IsUnit (kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P) :=
  (isUnit_kktMatrix_iff hA).mpr (isUnit_reducedHessian_of_pos (jacobianMatrix Q A P) W hε)

/-- For invertible `A` and `0 < ε`, the full-space KKT system $\mathcal{M} \xi = b$ admits a
unique solution $\xi$. -/
theorem existsUnique_kkt_solution_of_pos
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ) {A : Matrix UIdx UIdx ℂ}
    (P : Matrix UIdx SIdx ℂ) (r : DIdx → ℂ) (s_n : SIdx → ℂ) {ε : ℝ}
    (hA : IsUnit A) (hε : 0 < ε) :
    ∃! ξ : (UIdx ⊕ SIdx) ⊕ UIdx → ℂ,
      kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P *ᵥ ξ =
        kktRhs Q W (regMatrix SIdx ε) r s_n := by
  set M := kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P
  set b := kktRhs Q W (regMatrix SIdx ε) r s_n
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp (isUnit_kktMatrix_of_pos Q W P hA hε)
  refine ⟨M⁻¹ *ᵥ b, ?_, fun ξ hξ ↦ ?_⟩
  · dsimp only; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  · dsimp only at hξ; rw [← hξ, mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]

/-- When `A` is invertible and `0 < ε`, the parameter update `δs` obtained from the KKT system
coincides with the unique solution `δs_red` of the reduced normal system. -/
theorem kkt_controlUpdate_eq_reducedNormal
    [Fintype UIdx] [DecidableEq UIdx] [Fintype SIdx] [DecidableEq SIdx] [Fintype DIdx]
    {Q : Matrix DIdx UIdx ℂ} {W : Matrix DIdx DIdx ℝ} {A : Matrix UIdx UIdx ℂ}
    {P : Matrix UIdx SIdx ℂ} {r : DIdx → ℂ} {s_n : SIdx → ℂ} {ε : ℝ}
    {δu : UIdx → ℂ} {δs δs_red : SIdx → ℂ} {lam : UIdx → ℂ} (hA : IsUnit A) (hε : 0 < ε)
    (hkkt : kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P *ᵥ Matrix.vec3 δu δs lam =
      kktRhs Q W (regMatrix SIdx ε) r s_n)
    (hred : reducedHessian (jacobianMatrix Q A P) W (regMatrix SIdx ε) *ᵥ δs_red =
      reducedRhs (jacobianMatrix Q A P) W (regMatrix SIdx ε) r s_n) :
    δs = δs_red :=
  (posDef_reducedHessian_of_pos (jacobianMatrix Q A P) W hε).mulVec_injective
    (((kktMatrix_mulVec_vec3_iff_reducedNormalSystem hA).mp hkkt).2.2.trans hred.symm)

/-! ### 5. Hermitian Indefiniteness of the KKT Matrix -/

/-- If `F` and `L` are Hermitian, then `kktMatrix F L A P` is Hermitian. -/
theorem isHermitian_kktMatrix {F : Matrix UIdx UIdx ℂ} {L : Matrix SIdx SIdx ℂ}
    (hF : F.IsHermitian) (hL : L.IsHermitian)
    (A : Matrix UIdx UIdx ℂ) (P : Matrix UIdx SIdx ℂ) : (kktMatrix F L A P).IsHermitian := by
  simp only [IsHermitian, kktMatrix, Matrix.fromBlocks3_conjTranspose, hF.eq, hL.eq,
    conjTranspose_zero, conjTranspose_neg, conjTranspose_conjTranspose]

/-- Real-part quadratic form of `kktMatrix F L A P` along `Matrix.vec3 δu 0 lam`. -/
theorem re_star_vec3_zero_dotProduct_kktMatrix_mulVec [Fintype UIdx] [Fintype SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ) (A : Matrix UIdx UIdx ℂ)
    (P : Matrix UIdx SIdx ℂ) (δu lam : UIdx → ℂ) :
    (star (Matrix.vec3 δu (0 : SIdx → ℂ) lam) ⬝ᵥ
        (kktMatrix F L A P *ᵥ Matrix.vec3 δu (0 : SIdx → ℂ) lam)).re =
      (star δu ⬝ᵥ (F *ᵥ δu)).re + 2 * (star lam ⬝ᵥ (A *ᵥ δu)).re := by
  have hstar : star (Matrix.vec3 δu (0 : SIdx → ℂ) lam) = Matrix.vec3 (star δu) 0 (star lam) := by
    ext ((i | j) | k) <;> simp
  rw [hstar, kktMatrix_mulVec_vec3, Matrix.dotProduct_vec3, mulVec_zero, mulVec_zero, zero_sub,
    sub_zero, zero_dotProduct, add_zero, dotProduct_add, Complex.add_re, Complex.add_re,
    re_star_dotProduct_mulVec δu Aᴴ lam, conjTranspose_conjTranspose]
  ring

/-- Whenever `A ≠ 0`, the KKT matrix `kktMatrix F L A P` is strictly indefinite: neither
`kktMatrix F L A P` nor `-kktMatrix F L A P` is positive semidefinite. -/
theorem kktMatrix_indefinite [Finite UIdx] [Finite SIdx]
    (F : Matrix UIdx UIdx ℂ) (L : Matrix SIdx SIdx ℂ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (hA : A ≠ 0) :
    ¬ (kktMatrix F L A P).PosSemidef ∧ ¬ (-kktMatrix F L A P).PosSemidef := by
  have := Fintype.ofFinite UIdx
  have := Fintype.ofFinite SIdx
  classical
  have hex : ∃ i j : UIdx, A i j ≠ 0 := by
    by_contra! hzero; exact hA (Matrix.ext fun i j ↦ hzero i j)
  obtain ⟨i₀, j₀, hij⟩ := hex
  let δu : UIdx → ℂ := Pi.single j₀ 1
  let w : UIdx → ℂ := A *ᵥ δu
  have hw : w ≠ 0 := by
    intro hw0
    have h0 : (A *ᵥ Pi.single j₀ 1) i₀ = 0 := congrFun hw0 i₀
    exact hij (by simpa using h0)
  let α : ℝ := l2Norm w ^ 2
  have hα_ne : α ≠ 0 := (sq_pos_of_pos (l2Norm_pos_iff.mpr hw)).ne'
  let β : ℝ := (star δu ⬝ᵥ (F *ᵥ δu)).re
  have hquad : ∀ c : ℝ,
      (star (Matrix.vec3 δu (0 : SIdx → ℂ) ((c : ℂ) • w)) ⬝ᵥ
        (kktMatrix F L A P *ᵥ Matrix.vec3 δu (0 : SIdx → ℂ) ((c : ℂ) • w))).re =
        β + 2 * c * α := by
    intro c
    rw [re_star_vec3_zero_dotProduct_kktMatrix_mulVec, star_smul, smul_dotProduct,
      RCLike.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← l2Norm_sq_eq_re_star_dotProduct]
    dsimp [α]; ring
  refine ⟨fun hpos ↦ ?_, fun hneg ↦ ?_⟩
  · let c : ℝ := -(abs β + 1) / (2 * α)
    let ξ := Matrix.vec3 δu (0 : SIdx → ℂ) ((c : ℂ) • w)
    have hge : 0 ≤ (star ξ ⬝ᵥ (kktMatrix F L A P *ᵥ ξ)).re := hpos.re_dotProduct_nonneg ξ
    have hval : (star ξ ⬝ᵥ (kktMatrix F L A P *ᵥ ξ)).re = β - (abs β + 1) := by
      rw [hquad c]; dsimp [c]; field_simp [hα_ne]; ring
    linarith [le_abs_self β]
  · let c : ℝ := (abs β + 1) / (2 * α)
    let ξ := Matrix.vec3 δu (0 : SIdx → ℂ) ((c : ℂ) • w)
    have hge : 0 ≤ (star ξ ⬝ᵥ ((-kktMatrix F L A P) *ᵥ ξ)).re := hneg.re_dotProduct_nonneg ξ
    have hval : (star ξ ⬝ᵥ ((-kktMatrix F L A P) *ᵥ ξ)).re = -β - (abs β + 1) := by
      rw [neg_mulVec, dotProduct_neg, Complex.neg_re, hquad c]; dsimp [c]; field_simp [hα_ne]; ring
    linarith [neg_le_abs β]

/-- Combined Hermitian indefiniteness theorem for the KKT matrix under `[Nonempty UIdx]` and
invertible forward operator `A`. -/
theorem isHermitian_and_indefinite_kktMatrix_of_isUnit
    [Nonempty UIdx] [Fintype UIdx] [DecidableEq UIdx] [Finite SIdx] [DecidableEq SIdx]
    [Fintype DIdx] (Q : Matrix DIdx UIdx ℂ) (W : Matrix DIdx DIdx ℝ)
    {A : Matrix UIdx UIdx ℂ} (P : Matrix UIdx SIdx ℂ) (ε : ℝ) (hA : IsUnit A) :
    (kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P).IsHermitian ∧
      ¬ (kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P).PosSemidef ∧
      ¬ (-kktMatrix (weightedObsGram Q W) (regMatrix SIdx ε) A P).PosSemidef := by
  have hAne : A ≠ 0 := by
    intro h0; rw [h0] at hA
    obtain ⟨B, hB⟩ := isUnit_iff_exists_inv.mp hA
    have hmul := congrFun (congrFun hB (Classical.arbitrary UIdx)) (Classical.arbitrary UIdx)
    simp at hmul
  exact ⟨isHermitian_kktMatrix (isHermitian_weightedObsGram Q W) (isHermitian_regMatrix ε) A P,
    kktMatrix_indefinite (weightedObsGram Q W) (regMatrix SIdx ε) P hAne⟩

end FullSpace

/-! ### 6. Source Discrepancy Counterexamples and Multi-Source Non-Vacuity Witness -/

section CounterexamplesAndWitnesses

/-- Concrete `Fin 1` counterexample with real diagonal weight matrix $W = 2 I$, invertible forward
operator $A = I$, diagonal coupling $P = I$, observation $Q = I$, and $\varepsilon = 1 > 0$:
the unique global minimizer $\delta s_{\mathrm{opt}} = 4/5$ of `reducedObjective` solves the
repaired normal equation with right-hand side $J^* W^T W r - L s_n$, whereas the candidate
$\delta s_{\mathrm{written}} = 2/5$ solving $H \delta s = W^T J^* r - L s_n$ is strictly
suboptimal. -/
theorem erratum_weighted_reducedRhs_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (2 : ℝ))
    let Q : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let G : Matrix (Fin 1) (Fin 1) ℂ := A⁻¹ * P
    let J : Matrix (Fin 1) (Fin 1) ℂ := jacobianMatrix Q A P
    let L : Matrix (Fin 1) (Fin 1) ℂ := regMatrix (Fin 1) 1
    let r : Fin 1 → ℂ := fun _ ↦ 1
    let s_n : Fin 1 → ℂ := 0
    let δs_opt : Fin 1 → ℂ := fun _ ↦ (4 / 5 : ℂ)
    let δs_written : Fin 1 → ℂ := fun _ ↦ (2 / 5 : ℂ)
    IsUnit A ∧
      reducedHessian J W L *ᵥ δs_opt = reducedRhs J W L r s_n ∧
      reducedHessian J W L *ᵥ δs_written = ((Wᵀ.map Complex.ofReal) * Jᴴ) *ᵥ r - L *ᵥ s_n ∧
      reducedObjective W Q G r 1 s_n δs_opt < reducedObjective W Q G r 1 s_n δs_written := by
  intro W Q A P G J L r s_n δs_opt δs_written
  have hnorm_opt : reducedHessian J W L *ᵥ δs_opt = reducedRhs J W L r s_n := by
    ext i; fin_cases i
    simp [W, Q, A, P, J, L, r, s_n, δs_opt, jacobianMatrix, reducedHessian, reducedRhs, regMatrix,
      mulVec, dotProduct]; norm_num
  have hnorm_written :
      reducedHessian J W L *ᵥ δs_written = ((Wᵀ.map Complex.ofReal) * Jᴴ) *ᵥ r - L *ᵥ s_n := by
    ext i; fin_cases i
    simp [W, Q, A, P, J, L, r, s_n, δs_written, jacobianMatrix, reducedHessian, regMatrix,
      mulVec, dotProduct]; norm_num
  have hJG : Q * G = J := by simp [Q, A, P, G, J, jacobianMatrix]
  have hne : δs_written ≠ δs_opt := by
    intro h; have h0 := congrFun h 0; norm_num [δs_written, δs_opt] at h0
  exact ⟨isUnit_one, hnorm_opt, hnorm_written,
    isStrictGlobalMin_reducedObjective_of_pos zero_lt_one (hJG.symm ▸ hnorm_opt) hne⟩

/-- Concrete `Fin 1` counterexample with real diagonal weight matrix $W = 2 I$ showing that the
exact solution $(\delta u, \delta s, \lambda) = (4/5, 4/5, 4/5)$ of the weighted KKT system
satisfies `kktMatrix_mulVec_vec3_iff_normalSystem`, whereas omitting $W^T W$ in the eliminated
$\lambda$ and $\delta s$ equations fails to hold. -/
theorem erratum_weighted_kktElim_counterexample :
    let W : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ ↦ (2 : ℝ))
    let Q : Matrix (Fin 1) (Fin 1) ℂ := 1
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let L : Matrix (Fin 1) (Fin 1) ℂ := regMatrix (Fin 1) 1
    let r : Fin 1 → ℂ := fun _ ↦ 1
    let s_n : Fin 1 → ℂ := 0
    let δu : Fin 1 → ℂ := fun _ ↦ (4 / 5 : ℂ)
    let δs : Fin 1 → ℂ := fun _ ↦ (4 / 5 : ℂ)
    let lam : Fin 1 → ℂ := fun _ ↦ (4 / 5 : ℂ)
    kktMatrix (weightedObsGram Q W) L A P *ᵥ Matrix.vec3 δu δs lam = kktRhs Q W L r s_n ∧
      lam ≠ (Aᴴ)⁻¹ *ᵥ (Qᴴ *ᵥ r - (Qᴴ * Q * A⁻¹ * P) *ᵥ δs) ∧
      (Pᴴ * (Aᴴ)⁻¹ * Qᴴ * Q * A⁻¹ * P + L) *ᵥ δs ≠ (Pᴴ * (Aᴴ)⁻¹ * Qᴴ) *ᵥ r - L *ᵥ s_n := by
  intro W Q A P L r s_n δu δs lam
  refine ⟨?_, ?_, ?_⟩
  · rw [kktMatrix_mulVec_vec3, kktRhs, Matrix.vec3_ext_iff]
    refine ⟨?_, ?_, ?_⟩
    · ext i; fin_cases i
      simp [W, Q, A, r, δu, lam, weightedObsGram, mulVec, dotProduct]; norm_num
    · ext i; fin_cases i; simp [P, L, s_n, δs, lam, regMatrix, mulVec, dotProduct]
    · ext i; fin_cases i; simp [A, P, δu, δs]
  · intro hlam
    have h0 : (4 / 5 : ℂ) = 1 - 4 / 5 := by
      simpa [A, P, Q, r, δs, lam, mulVec, dotProduct] using congrFun hlam 0
    norm_num at h0
  · intro hds
    have h0 : ((1 : ℂ) + 1) * (4 / 5) = 1 := by
      simpa [A, P, Q, L, r, s_n, δs, regMatrix, mulVec, dotProduct] using congrFun hds 0
    norm_num at h0

/-- Joint non-vacuity witness on a two-source complex non-Hermitian forward system (`KIdx = Fin 2`,
state dimension `2` per source, parameter dimension `2`) simultaneously inhabiting the multi-source
normal-system decomposition, positive-definite reduced Hessian, Hermitian indefinite KKT matrix,
and unique global Lagrangian saddle point. -/
theorem exists_twoSource_kkt_saddlePoint_witness :
    ∃ (Q_k : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℂ)
      (W_k : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (A_k : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ)
      (P_k : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ)
      (r : (Σ _ : Fin 2, Fin 1) → ℂ) (s_n : Fin 2 → ℂ)
      (δu : (Σ _ : Fin 2, Fin 2) → ℂ) (δs : Fin 2 → ℂ) (lam : (Σ _ : Fin 2, Fin 2) → ℂ),
      (∀ k, IsUnit (A_k k) ∧ ¬ (A_k k).IsHermitian) ∧
      (reducedHessian
        (jacobianMatrix (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' A_k)
          (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s))
        (Matrix.blockDiagonal' W_k) (regMatrix (Fin 2) 1)).PosDef ∧
      ¬ (kktMatrix
          (weightedObsGram (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' W_k))
          (regMatrix (Fin 2) 1) (Matrix.blockDiagonal' A_k)
          (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s)).PosSemidef ∧
      ((∀ lam',
          fullSpaceLagrangian (Matrix.blockDiagonal' W_k) (Matrix.blockDiagonal' Q_k)
            (Matrix.blockDiagonal' A_k) (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s)
            r 1 s_n δu δs lam' ≤
          fullSpaceLagrangian (Matrix.blockDiagonal' W_k) (Matrix.blockDiagonal' Q_k)
            (Matrix.blockDiagonal' A_k) (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s)
            r 1 s_n δu δs lam) ∧
        (∀ u' s',
          fullSpaceLagrangian (Matrix.blockDiagonal' W_k) (Matrix.blockDiagonal' Q_k)
            (Matrix.blockDiagonal' A_k) (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s)
            r 1 s_n δu δs lam ≤
          fullSpaceLagrangian (Matrix.blockDiagonal' W_k) (Matrix.blockDiagonal' Q_k)
            (Matrix.blockDiagonal' A_k) (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s)
            r 1 s_n u' s' lam)) := by
  let Q_k : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 2) ℂ :=
    fun _ ↦ Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let W_k : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun k ↦ if k = 0 then 1 else 2 • 1
  let A_k : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ :=
    fun _ ↦ Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  let P_k : ∀ _ : Fin 2, Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let r : (Σ _ : Fin 2, Fin 1) → ℂ := fun _ ↦ 1
  let s_n : Fin 2 → ℂ := 0
  have hA_unit : ∀ k, IsUnit (A_k k) := by
    intro k
    refine isUnit_iff_exists_inv.mpr ⟨(-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_⟩
    rw [smul_mul_smul_comm, Matrix.one_mul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hA_nonherm : ∀ k, ¬ (A_k k).IsHermitian := by
    intro k hk
    have him : (-1 : ℝ) = 1 := by
      simpa [A_k, conjTranspose_apply] using congrArg Complex.im (congrFun (congrFun hk.eq 0) 0)
    norm_num at him
  have hAtot_unit : IsUnit (Matrix.blockDiagonal' A_k) := by
    refine isUnit_iff_exists_inv'.mpr ⟨Matrix.blockDiagonal' (fun k ↦ (A_k k)⁻¹), ?_⟩
    rw [← Matrix.blockDiagonal'_mul]
    have hmul : (fun k ↦ (A_k k)⁻¹ * A_k k) = 1 := by
      ext k i j
      rw [Matrix.nonsing_inv_mul _ ((A_k k).isUnit_iff_isUnit_det.mp (hA_unit k)), Pi.one_apply]
    rw [hmul, Matrix.blockDiagonal'_one]
  obtain ⟨ξ, hξ, _⟩ :=
    existsUnique_kkt_solution_of_pos (Matrix.blockDiagonal' Q_k) (Matrix.blockDiagonal' W_k)
      (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s) r s_n hAtot_unit zero_lt_one
  let δu : (Σ _ : Fin 2, Fin 2) → ℂ := fun i ↦ ξ (Sum.inl (Sum.inl i))
  let δs : Fin 2 → ℂ := fun j ↦ ξ (Sum.inl (Sum.inr j))
  let lam : (Σ _ : Fin 2, Fin 2) → ℂ := fun i ↦ ξ (Sum.inr i)
  rw [← Matrix.vec3_surjective ξ] at hξ
  have hind :=
    isHermitian_and_indefinite_kktMatrix_of_isUnit (Matrix.blockDiagonal' Q_k)
      (Matrix.blockDiagonal' W_k) (Matrix.of fun ku s ↦ P_k ku.1 ku.2 s) 1 hAtot_unit
  exact ⟨Q_k, W_k, A_k, P_k, r, s_n, δu, δs, lam, fun k ↦ ⟨hA_unit k, hA_nonherm k⟩,
    posDef_reducedHessian_of_pos _ _ zero_lt_one, hind.2.1,
    (isSaddlePoint_fullSpaceLagrangian_iff_kkt zero_le_one).mpr hξ⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2204_06489
