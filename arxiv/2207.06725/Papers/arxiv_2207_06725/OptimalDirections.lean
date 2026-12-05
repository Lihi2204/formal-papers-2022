module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Zamolo, Davide Miotti, Enrico
   Nobile, "Accurate Stabilization Techniques for RBF-FD Meshless Discretizations with Neumann
   Boundary Conditions", arXiv:2207.06725 (v1), https://arxiv.org/abs/2207.06725v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2207_06725.DMatrix

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Optimal Boundary Directions for RBF-FD Neumann Conditioning

Constrained maximization of `det(H(G, N))` over unit normals, Lagrange stationarity, sign-flip
parity, spectral decoupling (`m_B = 2`), planar extrema (`m_B = 3`), and Schur iteration.

## Main declarations
- Stationarity & parity: `normalLagrangian`, `optAuxVec`, `hasDerivAt_normalLagrangian`,
  `inner_optAuxVec_self`, `eq_signed_norm_inv_smul_optAuxVec`,
  `optAuxVec_eq_lagrange_of_isLocalMaxOn`, `det_rowInnerOp_smul`, `abs_det_rowInnerOp_signFlip`.
- Two & three boundary nodes: `twoNodeMatrix`, `twoNodeGramLeft`, `twoNodeGramRight`,
  `twoNode_decoupled_of_coupled`, `twoNode_eigenvalue_eq_and_pos`, `det_rowInnerOp_twoNode_eigen`,
  `finrank_ker_twoNodeMatrix`, `threeNodeExampleG`, `threeNodeExampleG_two_inequiv_extrema`.
- Schur iteration: `optDirIterStep`, `schurMinorMatrix`, `optAuxVec_eq_schur`, `diagInitNormal`,
  `geomInitNormal`.

## Source correspondence
From `arXiv:2207.06725v1`: `sections/Neumann.tex` and
`sections/Appendix2.tex`.

## Formalization Notes
None.
-/

public noncomputable section

namespace Papers.arxiv_2207_06725

open Filter Topology Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Constrained Optimization, Lagrangian Stationarity, and Sign-Flip Parity -/

section LagrangianAndParity

variable {d : ℕ} {ιB : Type*}

private lemma signFlip_abs {σ : ιB → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (i : ιB) : |σ i| = 1 := by
  rcases hσ i with h | h <;> simp [h]
private lemma signFlip_inv {σ : ιB → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (M : DVec ιB d) :
    (fun i ↦ σ i • (σ i • M i)) = M := by
  ext i η; have hsq : σ i * σ i = 1 := by rcases hσ i with h | h <;> simp [h]
  simp [← mul_smul, hsq]

variable [Fintype ιB] [DecidableEq ιB]

/-- Lagrangian `det(H(G, N)) - ∑ i, ν i * (‖N i‖^2 - 1)` for constrained normal optimization. -/
def normalLagrangian (G : DMatrix ιB ιB d) (N : DVec ιB d) (ν : ιB → ℝ) : ℝ :=
  (rowInnerOp G N).det - ∑ i : ιB, ν i * (‖N i‖ ^ 2 - 1)
/-- Auxiliary gradient vector `t_i ∈ ℝ^d` with `η`-th coordinate `det(H(G, N_{i, η}))`. -/
def optAuxVec (G : DMatrix ιB ιB d) (N : DVec ιB d) (i : ιB) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun η ↦ (rowInnerOp G (updateBasisVec N i η)).det
@[simp, grind =] theorem optAuxVec_apply (G : DMatrix ιB ιB d) (N : DVec ιB d) (i : ιB)
    (η : Fin d) : optAuxVec G N i η = (rowInnerOp G (updateBasisVec N i η)).det := by rfl

/-- Coordinate partial derivative of `normalLagrangian G N ν` with respect to `N i η`. -/
theorem hasDerivAt_normalLagrangian (G : DMatrix ιB ιB d) (N : DVec ιB d) (ν : ιB → ℝ)
    (i : ιB) (η : Fin d) : HasDerivAt (fun t : ℝ ↦ normalLagrangian G
      (Function.update N i (N i + (t - N i η) • EuclideanSpace.single η (1 : ℝ))) ν)
      (optAuxVec G N i η - 2 * ν i * N i η) (N i η) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single η (1 : ℝ)
  have he : ‖e‖ ^ 2 = 1 ∧ ⟪N i, e⟫_ℝ = N i η :=
    ⟨by rw [EuclideanSpace.norm_sq_eq]; simp [e], by simp [e, EuclideanSpace.inner_single_right]⟩
  have hfun : (fun t : ℝ ↦ normalLagrangian G (Function.update N i (N i + (t - N i η) • e)) ν) =
      fun t ↦ (rowInnerOp G (Function.update N i (N i + (t - N i η) • e))).det -
        ((∑ j, ν j * (‖N j‖ ^ 2 - 1)) - ν i * (N i η) ^ 2 + ν i * t ^ 2) := by
    ext t; dsimp [normalLagrangian]
    have hd : (∑ j, ν j * (‖Function.update N i (N i + (t - N i η) • e) j‖ ^ 2 - 1)) -
        ∑ j, ν j * (‖N j‖ ^ 2 - 1) = ν i * (‖N i + (t - N i η) • e‖ ^ 2 - ‖N i‖ ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [mul_sub]
    have hsq : ‖N i + (t - N i η) • e‖ ^ 2 - ‖N i‖ ^ 2 = t ^ 2 - (N i η) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he.1, mul_one,
        inner_smul_right, he.2]; ring
    linarith [hd, congrArg (ν i * ·) hsq]
  rw [hfun]; refine (hasDerivAt_det_rowInnerOp G N i η).fun_sub ?_
  convert (hasDerivAt_const (N i η) ((∑ j, ν j * (‖N j‖ ^ 2 - 1)) - ν i * (N i η) ^ 2)).fun_add
    (((hasDerivAt_id' (N i η)).fun_pow' 2).const_mul (ν i)) using 1
  simp [Finset.sum_range_succ]; ring
/-- Functional `deriv` form of the coordinate partial derivative of `normalLagrangian`. -/
theorem deriv_normalLagrangian (G : DMatrix ιB ιB d) (N : DVec ιB d) (ν : ιB → ℝ) (i : ιB)
    (η : Fin d) : deriv (fun t : ℝ ↦ normalLagrangian G
      (Function.update N i (N i + (t - N i η) • EuclideanSpace.single η (1 : ℝ))) ν) (N i η) =
      optAuxVec G N i η - 2 * ν i * N i η := (hasDerivAt_normalLagrangian G N ν i η).deriv

/-- Cofactor dot-product expansion `det(H(G, update N i w)) = ⟪optAuxVec G N i, w⟫_ℝ`. -/
theorem det_rowInnerOp_update_eq_inner_optAuxVec (G : DMatrix ιB ιB d) (N : DVec ιB d) (i : ιB)
    (w : EuclideanSpace ℝ (Fin d)) :
    (rowInnerOp G (Function.update N i w)).det = ⟪optAuxVec G N i, w⟫_ℝ := by
  rw [← sum_coord_mul_det_updateBasisVec G (Function.update N i w) i, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun η _ ↦ by
    simp [show updateBasisVec (Function.update N i w) i η = updateBasisVec N i η by
      simp [updateBasisVec_def], optAuxVec_apply]
/-- Euler identity `⟪optAuxVec G N i, N i⟫_ℝ = det(H(G, N))`. -/
theorem inner_optAuxVec_self (G : DMatrix ιB ιB d) (N : DVec ιB d) (i : ιB) :
    ⟪optAuxVec G N i, N i⟫_ℝ = (rowInnerOp G N).det := by
  simpa using (det_rowInnerOp_update_eq_inner_optAuxVec G N i (N i)).symm

/-- At a unit-norm stationary normal, `2 * ν i = det(H(G, N))`. -/
theorem two_mul_lagrangeMultiplier_eq_det {G : DMatrix ιB ιB d} {N : DVec ιB d} {ν : ιB → ℝ}
    {i : ιB} (hstat : optAuxVec G N i = (2 * ν i) • N i) (hunit : ‖N i‖ = 1) :
    2 * ν i = (rowInnerOp G N).det := by
  have h := inner_optAuxVec_self G N i
  rwa [hstat, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hunit, one_pow,
    mul_one] at h
/-- At a unit-norm stationary normal, `‖optAuxVec G N i‖ = |det(H(G, N))|`. -/
theorem norm_optAuxVec_eq_abs_det {G : DMatrix ιB ιB d} {N : DVec ιB d} {ν : ιB → ℝ} {i : ιB}
    (hstat : optAuxVec G N i = (2 * ν i) • N i) (hunit : ‖N i‖ = 1) :
    ‖optAuxVec G N i‖ = |(rowInnerOp G N).det| := by
  rw [hstat, norm_smul, Real.norm_eq_abs, two_mul_lagrangeMultiplier_eq_det hstat hunit, hunit,
    mul_one]
/-- Nonzero determinant at a stationary normal gives `N i = (det / |det|) • (‖t_i‖⁻¹ • t_i)`. -/
theorem eq_signed_norm_inv_smul_optAuxVec {G : DMatrix ιB ιB d} {N : DVec ιB d} {ν : ιB → ℝ}
    {i : ιB} (hstat : optAuxVec G N i = (2 * ν i) • N i) (hunit : ‖N i‖ = 1)
    (hdet : (rowInnerOp G N).det ≠ 0) : optAuxVec G N i ≠ 0 ∧
      N i = ((rowInnerOp G N).det / |(rowInnerOp G N).det|) •
        (‖optAuxVec G N i‖⁻¹ • optAuxVec G N i) := by
  have hnorm := norm_optAuxVec_eq_abs_det hstat hunit
  refine ⟨fun h0 ↦ hdet (abs_eq_zero.mp (by simpa [h0] using hnorm.symm)), ?_⟩
  have habs_ne : |(rowInnerOp G N).det| ≠ 0 := abs_ne_zero.mpr hdet
  rw [hnorm, hstat, two_mul_lagrangeMultiplier_eq_det hstat hunit, smul_smul, smul_smul]
  have hsc : (rowInnerOp G N).det / |(rowInnerOp G N).det| * |(rowInnerOp G N).det|⁻¹ *
      (rowInnerOp G N).det = 1 := by
    have hsq := sq_abs (rowInnerOp G N).det; field_simp [habs_ne]; linarith
  rw [hsc, one_smul]
/-- Sign-alternative normalization `N i = ± ‖t_i‖⁻¹ • t_i` at a non-singular stationary point. -/
theorem eq_pm_norm_inv_smul_optAuxVec {G : DMatrix ιB ιB d} {N : DVec ιB d} {ν : ιB → ℝ} {i : ιB}
    (hstat : optAuxVec G N i = (2 * ν i) • N i) (hunit : ‖N i‖ = 1)
    (hdet : (rowInnerOp G N).det ≠ 0) : N i = ‖optAuxVec G N i‖⁻¹ • optAuxVec G N i ∨
      N i = -(‖optAuxVec G N i‖⁻¹ • optAuxVec G N i) := by
  have h := (eq_signed_norm_inv_smul_optAuxVec hstat hunit hdet).2
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · right; rw [h, abs_of_neg hneg, div_neg_eq_neg_div, div_self hdet, neg_one_smul]
  · left; rw [h, abs_of_pos hpos, div_self hdet, one_smul]

/-- Local maximizers on `{M | ∀ j, ‖M j‖ = 1}` satisfy Lagrange stationarity (`ν_i = det / 2`). -/
theorem optAuxVec_eq_lagrange_of_isLocalMaxOn {G : DMatrix ιB ιB d} {N : DVec ιB d}
    (hunit : ∀ j : ιB, ‖N j‖ = 1)
    (hmax : IsLocalMaxOn (fun M : DVec ιB d ↦ (rowInnerOp G M).det) {M | ∀ j, ‖M j‖ = 1} N)
    (i : ιB) : optAuxVec G N i = (2 * ((rowInnerOp G N).det / 2)) • N i := by
  have horth : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 → ⟪N i, w⟫_ℝ = 0 →
      ⟪optAuxVec G N i, w⟫_ℝ = 0 := fun w hw hNw ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun θ ↦ Real.cos θ • N i + Real.sin θ • w
    let c : ℝ → DVec ιB d := fun θ ↦ Function.update N i (γ θ)
    have hc0 : c 0 = N := by ext j η; by_cases hj : j = i <;> simp [c, γ, hj]
    have hγ_norm : ∀ θ, ‖γ θ‖ = 1 := fun θ ↦ by
      have hsq : ‖γ θ‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hNw,
          norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hunit i, hw, mul_one,
          mul_one, sq_abs, sq_abs]; linarith [Real.cos_sq_add_sin_sq θ]
      nlinarith [norm_nonneg (γ θ)]
    have hc_cont : Continuous c := continuous_pi fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [c] using (by fun_prop : Continuous γ)
      · simpa [c, hj] using continuous_const
    have hloc : IsLocalMax (fun θ ↦ (rowInnerOp G (c θ)).det) 0 :=
      isLocalMaxOn_univ_iff.mp <| IsLocalMaxOn.comp_continuousOn
        (f := fun M : DVec ιB d ↦ (rowInnerOp G M).det) (g := c) (s := Set.univ) (b := 0)
        (hc0.symm ▸ hmax) (fun θ _ ↦ Set.mem_preimage.mpr fun j ↦ by
          by_cases hj : j = i <;> simp [c, hj, hγ_norm, hunit])
        hc_cont.continuousOn (Set.mem_univ 0)
    have hval : (fun θ ↦ (rowInnerOp G (c θ)).det) =
        fun θ ↦ Real.cos θ * ⟪optAuxVec G N i, N i⟫_ℝ + Real.sin θ * ⟪optAuxVec G N i, w⟫_ℝ := by
      ext θ; rw [det_rowInnerOp_update_eq_inner_optAuxVec]
      simp [γ, inner_add_right, inner_smul_right]
    refine hloc.hasDerivAt_eq_zero (hval ▸ ?_)
    convert ((Real.hasDerivAt_cos 0).mul_const ⟪optAuxVec G N i, N i⟫_ℝ).fun_add
      ((Real.hasDerivAt_sin 0).mul_const ⟪optAuxVec G N i, w⟫_ℝ) using 1; simp
  let z : EuclideanSpace ℝ (Fin d) := optAuxVec G N i - (rowInnerOp G N).det • N i
  have hNz : ⟪N i, z⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_comm (optAuxVec G N i) (N i),
      inner_optAuxVec_self, real_inner_self_eq_norm_sq, hunit i, one_pow, mul_one, sub_self]
  have hz : z = 0 := by
    by_contra hz_ne; have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
    have htw := horth (‖z‖⁻¹ • z)
      (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hzn])
      (by simp [inner_smul_right, hNz])
    have htz := (mul_eq_zero.mp (by rwa [inner_smul_right] at htw)).resolve_left (inv_ne_zero hzn)
    exact hz_ne <| inner_self_eq_zero.mp <| by
      change ⟪optAuxVec G N i - (rowInnerOp G N).det • N i, z⟫_ℝ = 0
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, htz, hNz, mul_zero, sub_zero]
  rw [show 2 * ((rowInnerOp G N).det / 2) = (rowInnerOp G N).det by ring, sub_eq_zero.mp hz]
/-- Global maximizers on `{M | ∀ j, ‖M j‖ = 1}` satisfy Lagrange stationarity. -/
theorem optAuxVec_eq_lagrange_of_isMaxOn {G : DMatrix ιB ιB d} {N : DVec ιB d}
    (hunit : ∀ j : ιB, ‖N j‖ = 1)
    (hmax : IsMaxOn (fun M : DVec ιB d ↦ (rowInnerOp G M).det) {M | ∀ j, ‖M j‖ = 1} N)
    (i : ιB) : optAuxVec G N i = (2 * ((rowInnerOp G N).det / 2)) • N i :=
  optAuxVec_eq_lagrange_of_isLocalMaxOn hunit hmax.isLocalMaxOn i

/-- Row-wise scalar homogeneity `det(H(G, fun i ↦ σ i • N i)) = (∏ i, σ i) * det(H(G, N))`. -/
theorem det_rowInnerOp_smul (G : DMatrix ιB ιB d) (N : DVec ιB d) (σ : ιB → ℝ) :
    (rowInnerOp G (fun i ↦ σ i • N i)).det = (∏ i : ιB, σ i) * (rowInnerOp G N).det := by
  have hmat : rowInnerOp G (fun i ↦ σ i • N i) = Matrix.diagonal σ * rowInnerOp G N := by
    ext i j; simp [rowInnerOp_apply, Matrix.diagonal_mul, inner_smul_right]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
/-- Invariance of `|det(H(G, N))|` under arbitrary normal sign flips `σ i ∈ {1, -1}`. -/
theorem abs_det_rowInnerOp_signFlip (G : DMatrix ιB ιB d) (N : DVec ιB d) {σ : ιB → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    |(rowInnerOp G (fun i ↦ σ i • N i)).det| = |(rowInnerOp G N).det| := by
  rw [det_rowInnerOp_smul, abs_mul, Finset.abs_prod,
    Finset.prod_eq_one fun i _ ↦ signFlip_abs hσ i, one_mul]
/-- Even sign flips (`∏ i, σ i = 1`) preserve global maximizers on `{M | ∀ i, ‖M i‖ = 1}`. -/
theorem isMaxOn_det_rowInnerOp_of_even_signFlip {G : DMatrix ιB ιB d} {N : DVec ιB d} {σ : ιB → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (heven : (∏ i : ιB, σ i) = 1)
    (hmax : IsMaxOn (fun M : DVec ιB d ↦ (rowInnerOp G M).det) {M | ∀ i, ‖M i‖ = 1} N) :
    IsMaxOn (fun M : DVec ιB d ↦ (rowInnerOp G M).det) {M | ∀ i, ‖M i‖ = 1}
      (fun i ↦ σ i • N i) := fun M hM ↦ by
  change (rowInnerOp G M).det ≤ (rowInnerOp G (fun i ↦ σ i • N i)).det
  have hle : (rowInnerOp G (fun i ↦ σ i • M i)).det ≤ (rowInnerOp G N).det :=
    hmax fun i ↦ by rw [norm_smul, Real.norm_eq_abs, signFlip_abs hσ i, one_mul, hM i]
  conv_lhs => rw [← signFlip_inv hσ M, det_rowInnerOp_smul, heven, one_mul]
  conv_rhs => rw [det_rowInnerOp_smul, heven, one_mul]
  exact hle
/-- Odd sign flips (`∏ i, σ i = -1`) map maximizers on `{M | ∀ i, ‖M i‖ = 1}` to minimizers. -/
theorem isMinOn_det_rowInnerOp_of_odd_signFlip {G : DMatrix ιB ιB d} {N : DVec ιB d} {σ : ιB → ℝ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hodd : (∏ i : ιB, σ i) = -1)
    (hmax : IsMaxOn (fun M : DVec ιB d ↦ (rowInnerOp G M).det) {M | ∀ i, ‖M i‖ = 1} N) :
    IsMinOn (fun M : DVec ιB d ↦ (rowInnerOp G M).det) {M | ∀ i, ‖M i‖ = 1}
      (fun i ↦ σ i • N i) := fun M hM ↦ by
  change (rowInnerOp G (fun i ↦ σ i • N i)).det ≤ (rowInnerOp G M).det
  have hle : (rowInnerOp G (fun i ↦ σ i • M i)).det ≤ (rowInnerOp G N).det :=
    hmax fun i ↦ by rw [norm_smul, Real.norm_eq_abs, signFlip_abs hσ i, one_mul, hM i]
  conv_rhs => rw [← signFlip_inv hσ M, det_rowInnerOp_smul, hodd, neg_one_mul]
  rw [det_rowInnerOp_smul, hodd, neg_one_mul]; exact neg_le_neg hle

end LagrangianAndParity

/-! ### 2. Two Boundary Nodes (`m_B = 2`): Spectral Decoupling and Rank-Two Structure -/

section TwoBoundaryNodes

variable {d : ℕ}

/-- Tensor-difference `d × d` matrix `G = g_{0,0} ⊗ g_{1,1} - g_{0,1} ⊗ g_{1,0}`. -/
def twoNodeMatrix (G : DMatrix (Fin 2) (Fin 2) d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ G 0 0 a * G 1 1 b - G 0 1 a * G 1 0 b
@[simp, grind =] theorem twoNodeMatrix_apply (G : DMatrix (Fin 2) (Fin 2) d) (a b : Fin d) :
    twoNodeMatrix G a b = G 0 0 a * G 1 1 b - G 0 1 a * G 1 0 b := by rfl

private lemma toEuclideanLin_twoNodeMatrix_apply (G : DMatrix (Fin 2) (Fin 2) d)
    (v : EuclideanSpace ℝ (Fin d)) :
    (twoNodeMatrix G).toEuclideanLin v = ⟪G 1 1, v⟫_ℝ • G 0 0 - ⟪G 1 0, v⟫_ℝ • G 0 1 := by
  ext a; simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, twoNodeMatrix_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    RCLike.conj_to_real, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun b _ ↦ by ring
private lemma toEuclideanLin_transpose_twoNodeMatrix_apply (G : DMatrix (Fin 2) (Fin 2) d)
    (u : EuclideanSpace ℝ (Fin d)) :
    (twoNodeMatrix G)ᵀ.toEuclideanLin u = ⟪G 0 0, u⟫_ℝ • G 1 1 - ⟪G 0 1, u⟫_ℝ • G 1 0 := by
  have hT : (twoNodeMatrix G)ᵀ = twoNodeMatrix (Matrix.of ![![G 1 1, G 1 0], ![G 0 1, G 0 0]]) := by
    ext a b; simp [twoNodeMatrix_apply, mul_comm]
  simpa [hT] using toEuclideanLin_twoNodeMatrix_apply
    (Matrix.of ![![G 1 1, G 1 0], ![G 0 1, G 0 0]]) u
private lemma inner_toEuclideanLin_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪Aᵀ.toEuclideanLin x, y⟫_ℝ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Bilinear form identity `det(H(G, N)) = ⟪N 0, (twoNodeMatrix G).toEuclideanLin (N 1)⟫_ℝ`. -/
theorem det_rowInnerOp_twoNode (G : DMatrix (Fin 2) (Fin 2) d) (N : DVec (Fin 2) d) :
    (rowInnerOp G N).det = ⟪N 0, (twoNodeMatrix G).toEuclideanLin (N 1)⟫_ℝ := by
  rw [Matrix.det_fin_two, toEuclideanLin_twoNodeMatrix_apply, inner_sub_right, inner_smul_right,
    inner_smul_right, real_inner_comm (G 0 0) (N 0), real_inner_comm (G 0 1) (N 0)]
  simp only [rowInnerOp_apply]; ring
/-- Auxiliary gradient vector `optAuxVec G N 0 = (twoNodeMatrix G).toEuclideanLin (N 1)`. -/
theorem optAuxVec_twoNode_zero (G : DMatrix (Fin 2) (Fin 2) d) (N : DVec (Fin 2) d) :
    optAuxVec G N 0 = (twoNodeMatrix G).toEuclideanLin (N 1) := by
  apply ext_inner_right ℝ; intro w
  rw [← det_rowInnerOp_update_eq_inner_optAuxVec, det_rowInnerOp_twoNode]; simp [real_inner_comm]
/-- Auxiliary gradient vector `optAuxVec G N 1 = (twoNodeMatrix G)ᵀ.toEuclideanLin (N 0)`. -/
theorem optAuxVec_twoNode_one (G : DMatrix (Fin 2) (Fin 2) d) (N : DVec (Fin 2) d) :
    optAuxVec G N 1 = (twoNodeMatrix G)ᵀ.toEuclideanLin (N 0) := by
  apply ext_inner_right ℝ; intro w
  rw [← det_rowInnerOp_update_eq_inner_optAuxVec, det_rowInnerOp_twoNode,
    inner_toEuclideanLin_transpose]; simp

/-- Left Gram matrix `Q_1 = G * Gᵀ` for the first boundary normal. -/
def twoNodeGramLeft (G : DMatrix (Fin 2) (Fin 2) d) : Matrix (Fin d) (Fin d) ℝ :=
  twoNodeMatrix G * (twoNodeMatrix G)ᵀ
/-- Right Gram matrix `Q_2 = Gᵀ * G` for the second boundary normal. -/
def twoNodeGramRight (G : DMatrix (Fin 2) (Fin 2) d) : Matrix (Fin d) (Fin d) ℝ :=
  (twoNodeMatrix G)ᵀ * twoNodeMatrix G
private lemma posSemidef_transpose_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (Aᵀ * A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_mul], fun x ↦ ?_⟩
  rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (A.mulVec x i)
/-- Symmetry of `twoNodeGramLeft G`. -/
theorem isSymm_twoNodeGramLeft (G : DMatrix (Fin 2) (Fin 2) d) : (twoNodeGramLeft G).IsSymm := by
  rw [Matrix.IsSymm, twoNodeGramLeft, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Positive semidefiniteness of `twoNodeGramLeft G`. -/
theorem posSemidef_twoNodeGramLeft (G : DMatrix (Fin 2) (Fin 2) d) :
    (twoNodeGramLeft G).PosSemidef := by
  simpa [twoNodeGramLeft] using posSemidef_transpose_mul_self (twoNodeMatrix G)ᵀ
/-- Symmetry of `twoNodeGramRight G`. -/
theorem isSymm_twoNodeGramRight (G : DMatrix (Fin 2) (Fin 2) d) : (twoNodeGramRight G).IsSymm := by
  rw [Matrix.IsSymm, twoNodeGramRight, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Positive semidefiniteness of `twoNodeGramRight G`. -/
theorem posSemidef_twoNodeGramRight (G : DMatrix (Fin 2) (Fin 2) d) :
    (twoNodeGramRight G).PosSemidef := by
  simpa [twoNodeGramRight] using posSemidef_transpose_mul_self (twoNodeMatrix G)
/-- Intertwining identity `Gᵀ * Q_1 = Q_2 * Gᵀ`. -/
theorem transpose_mul_twoNodeGramLeft (G : DMatrix (Fin 2) (Fin 2) d) :
    (twoNodeMatrix G)ᵀ * twoNodeGramLeft G = twoNodeGramRight G * (twoNodeMatrix G)ᵀ := by
  rw [twoNodeGramLeft, twoNodeGramRight, Matrix.mul_assoc]
/-- Intertwining identity `G * Q_2 = Q_1 * G`. -/
theorem twoNodeMatrix_mul_twoNodeGramRight (G : DMatrix (Fin 2) (Fin 2) d) :
    twoNodeMatrix G * twoNodeGramRight G = twoNodeGramLeft G * twoNodeMatrix G := by
  rw [twoNodeGramLeft, twoNodeGramRight, Matrix.mul_assoc]

private lemma unit_and_self_of_signed_norm_inv {w x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hw : w ≠ 0) (hx : x = s • (‖w‖⁻¹ • w)) :
    ‖x‖ = 1 ∧ ⟪x, w⟫_ℝ = s * ‖w‖ ∧ w = (s * ‖w‖) • x := by
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by rw [hx, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_norm,
      hs_abs, one_mul, inv_mul_cancel₀ hw_pos.ne'],
    by rw [hx, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]; field_simp [hw_pos.ne'], ?_⟩
  rw [hx, smul_smul, smul_smul, show s * ‖w‖ * s * ‖w‖⁻¹ = 1 by
    calc s * ‖w‖ * s * ‖w‖⁻¹ = (s * s) * (‖w‖ * ‖w‖⁻¹) := by ring
      _ = 1 := by rw [hs_sq, mul_inv_cancel₀ hw_pos.ne', one_mul], one_smul]
/-- Any solution `(n1, n2)` of the coupled two-node stationarity equations with `s1, s2 ∈ {1, -1}`
and `G n2 ≠ 0` satisfies `Gᵀ n1 ≠ 0`, `s1 = s2`, and the positive-sign decoupled Gram equations. -/
theorem twoNode_decoupled_of_coupled {G : DMatrix (Fin 2) (Fin 2) d}
    {n1 n2 : EuclideanSpace ℝ (Fin d)} {s1 s2 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) (hGn2 : (twoNodeMatrix G).toEuclideanLin n2 ≠ 0)
    (hn1 : n1 = s1 • (‖(twoNodeMatrix G).toEuclideanLin n2‖⁻¹ •
      (twoNodeMatrix G).toEuclideanLin n2))
    (hn2 : n2 = s2 • (‖(twoNodeMatrix G)ᵀ.toEuclideanLin n1‖⁻¹ •
      (twoNodeMatrix G)ᵀ.toEuclideanLin n1)) :
    (twoNodeMatrix G)ᵀ.toEuclideanLin n1 ≠ 0 ∧ s1 = s2 ∧
      (twoNodeGramLeft G).toEuclideanLin n1 = ‖(twoNodeMatrix G).toEuclideanLin n2‖ ^ 2 • n1 ∧
      (twoNodeGramRight G).toEuclideanLin n2 = ‖(twoNodeMatrix G).toEuclideanLin n2‖ ^ 2 • n2 ∧
      n1 = ‖(twoNodeGramLeft G).toEuclideanLin n1‖⁻¹ • (twoNodeGramLeft G).toEuclideanLin n1 ∧
      n2 = ‖(twoNodeGramRight G).toEuclideanLin n2‖⁻¹ • (twoNodeGramRight G).toEuclideanLin n2 := by
  obtain ⟨hn1_norm, hinn1, hu_eq⟩ := unit_and_self_of_signed_norm_inv hs1 hGn2 hn1
  have hs1_ne : s1 ≠ 0 := by rcases hs1 with rfl | rfl <;> norm_num
  have hu_pos : 0 < ‖(twoNodeMatrix G).toEuclideanLin n2‖ := norm_pos_iff.mpr hGn2
  have hv_ne : (twoNodeMatrix G)ᵀ.toEuclideanLin n1 ≠ 0 := fun hv0 ↦
    mul_ne_zero hs1_ne hu_pos.ne' (hinn1.symm.trans <| by
      rw [inner_toEuclideanLin_transpose, hv0, inner_zero_left])
  obtain ⟨hn2_norm, hinn2, hv_eq⟩ := unit_and_self_of_signed_norm_inv hs2 hv_ne hn2
  have heq_sv : s1 * ‖(twoNodeMatrix G).toEuclideanLin n2‖ =
      s2 * ‖(twoNodeMatrix G)ᵀ.toEuclideanLin n1‖ := by
    rw [← hinn1, inner_toEuclideanLin_transpose, real_inner_comm, hinn2]
  have hs_eq : s1 = s2 := by
    have hv_pos : 0 < ‖(twoNodeMatrix G)ᵀ.toEuclideanLin n1‖ := norm_pos_iff.mpr hv_ne
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> first | rfl | linarith
  have hnorm_eq : ‖(twoNodeMatrix G).toEuclideanLin n2‖ =
      ‖(twoNodeMatrix G)ᵀ.toEuclideanLin n1‖ := mul_left_cancel₀ hs1_ne (hs_eq ▸ heq_sv)
  let r : ℝ := s1 * ‖(twoNodeMatrix G).toEuclideanLin n2‖
  have hu_r : (twoNodeMatrix G).toEuclideanLin n2 = r • n1 := hu_eq
  have hv_r : (twoNodeMatrix G)ᵀ.toEuclideanLin n1 = r • n2 := by
    dsimp [r]; rwa [← hs_eq, ← hnorm_eq] at hv_eq
  have hr_sq : r * r = ‖(twoNodeMatrix G).toEuclideanLin n2‖ ^ 2 := by
    have hs1_sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    calc r * r = (s1 * s1) * ‖(twoNodeMatrix G).toEuclideanLin n2‖ ^ 2 := by dsimp [r]; ring
      _ = _ := by rw [hs1_sq, one_mul]
  have hQ1 : (twoNodeGramLeft G).toEuclideanLin n1 =
      ‖(twoNodeMatrix G).toEuclideanLin n2‖ ^ 2 • n1 := by
    conv_lhs =>
      rw [twoNodeGramLeft, toEuclideanLin_mul_apply, hv_r, map_smul, hu_r, smul_smul, hr_sq]
  have hQ2 : (twoNodeGramRight G).toEuclideanLin n2 =
      ‖(twoNodeMatrix G).toEuclideanLin n2‖ ^ 2 • n2 := by
    conv_lhs =>
      rw [twoNodeGramRight, toEuclideanLin_mul_apply, hu_r, map_smul, hv_r, smul_smul, hr_sq]
  have hsq_pos : 0 < ‖(twoNodeMatrix G).toEuclideanLin n2‖ ^ 2 := sq_pos_of_pos hu_pos
  exact ⟨hv_ne, hs_eq, hQ1, hQ2,
    by rw [hQ1, norm_smul, Real.norm_eq_abs, abs_of_pos hsq_pos, hn1_norm, mul_one, smul_smul,
      inv_mul_cancel₀ hsq_pos.ne', one_smul],
    by rw [hQ2, norm_smul, Real.norm_eq_abs, abs_of_pos hsq_pos, hn2_norm, mul_one, smul_smul,
      inv_mul_cancel₀ hsq_pos.ne', one_smul]⟩
/-- Complementary-eigenvalue exclusion: any coupled solution `(n1, n2)` with `Q_1 n1 = λ_1 • n1`,
`Q_2 n2 = λ_2 • n2`, and `G n2 ≠ 0` belongs to the same positive eigenvalue `λ_1 = λ_2 > 0`. -/
theorem twoNode_eigenvalue_eq_and_pos {G : DMatrix (Fin 2) (Fin 2) d}
    {n1 n2 : EuclideanSpace ℝ (Fin d)} {s1 s2 lam1 lam2 : ℝ} (hs1 : s1 = 1 ∨ s1 = -1)
    (hs2 : s2 = 1 ∨ s2 = -1) (hGn2 : (twoNodeMatrix G).toEuclideanLin n2 ≠ 0)
    (hn1 : n1 = s1 • (‖(twoNodeMatrix G).toEuclideanLin n2‖⁻¹ •
      (twoNodeMatrix G).toEuclideanLin n2))
    (hn2 : n2 = s2 • (‖(twoNodeMatrix G)ᵀ.toEuclideanLin n1‖⁻¹ •
      (twoNodeMatrix G)ᵀ.toEuclideanLin n1))
    (heig1 : (twoNodeGramLeft G).toEuclideanLin n1 = lam1 • n1)
    (heig2 : (twoNodeGramRight G).toEuclideanLin n2 = lam2 • n2) : lam1 = lam2 ∧ 0 < lam2 := by
  obtain ⟨hv_ne, _, hQ1, hQ2, _, _⟩ := twoNode_decoupled_of_coupled hs1 hs2 hGn2 hn1 hn2
  have hn1_ne := norm_ne_zero_iff.mp <|
    (unit_and_self_of_signed_norm_inv hs1 hGn2 hn1).1.symm ▸ one_ne_zero
  have hn2_ne := norm_ne_zero_iff.mp <|
    (unit_and_self_of_signed_norm_inv hs2 hv_ne hn2).1.symm ▸ one_ne_zero
  have hlam1 := smul_left_injective ℝ hn1_ne (heig1.symm.trans hQ1)
  have hlam2 := smul_left_injective ℝ hn2_ne (heig2.symm.trans hQ2)
  exact ⟨hlam1.trans hlam2.symm, hlam2 ▸ sq_pos_of_pos (norm_pos_iff.mpr hGn2)⟩

/-- Any null eigenvector `n2` of `Q_2 = Gᵀ * G` satisfies `G n2 = 0`, hence cannot satisfy the
unit-normalized coupled stationarity equation `n1 = ± ‖G n2‖⁻¹ • G n2`. -/
theorem twoNodeMatrix_apply_eq_zero_of_gramRight_eq_zero {G : DMatrix (Fin 2) (Fin 2) d}
    {n2 : EuclideanSpace ℝ (Fin d)} (hQ2 : (twoNodeGramRight G).toEuclideanLin n2 = 0) :
    (twoNodeMatrix G).toEuclideanLin n2 = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_toEuclideanLin_transpose, ← toEuclideanLin_mul_apply, ← twoNodeGramRight, hQ2,
    inner_zero_left]

/-- Symmetrically, any null eigenvector `n1` of `Q_1 = G * Gᵀ` satisfies `Gᵀ n1 = 0`. -/
theorem twoNodeMatrix_transpose_apply_eq_zero_of_gramLeft_eq_zero {G : DMatrix (Fin 2) (Fin 2) d}
    {n1 : EuclideanSpace ℝ (Fin d)} (hQ1 : (twoNodeGramLeft G).toEuclideanLin n1 = 0) :
    (twoNodeMatrix G)ᵀ.toEuclideanLin n1 = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_toEuclideanLin_transpose, Matrix.transpose_transpose, ← toEuclideanLin_mul_apply,
    ← twoNodeGramLeft, hQ1, inner_zero_left]
/-- Critical-value identity: for `n1 = ‖G n2‖⁻¹ • G n2` (`G n2 ≠ 0`), `‖n2‖ = 1`, and
`Q_2 n2 = λ • n2`, we have `det(H(G, ![n1, n2])) = ‖G n2‖` and `‖G n2‖ = √λ`. -/
theorem det_rowInnerOp_twoNode_eigen {G : DMatrix (Fin 2) (Fin 2) d}
    {n1 n2 : EuclideanSpace ℝ (Fin d)} {lam : ℝ} (hGn2 : (twoNodeMatrix G).toEuclideanLin n2 ≠ 0)
    (hn1 : n1 = ‖(twoNodeMatrix G).toEuclideanLin n2‖⁻¹ • (twoNodeMatrix G).toEuclideanLin n2)
    (hn2 : ‖n2‖ = 1) (heig2 : (twoNodeGramRight G).toEuclideanLin n2 = lam • n2) :
    (rowInnerOp G ![n1, n2]).det = ‖(twoNodeMatrix G).toEuclideanLin n2‖ ∧
      ‖(twoNodeMatrix G).toEuclideanLin n2‖ = Real.sqrt lam := by
  let u := (twoNodeMatrix G).toEuclideanLin n2
  have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hGn2
  have hdet : (rowInnerOp G ![n1, n2]).det = ‖u‖ := by
    rw [det_rowInnerOp_twoNode]; change ⟪n1, u⟫_ℝ = ‖u‖
    rw [hn1, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    change ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖; field_simp [hu_ne]
  have hsq : ‖u‖ ^ 2 = lam := by
    calc ‖u‖ ^ 2 = ⟪(twoNodeMatrix G)ᵀ.toEuclideanLin u, n2⟫_ℝ :=
          (real_inner_self_eq_norm_sq u).symm.trans (inner_toEuclideanLin_transpose _ u n2)
      _ = ⟪(twoNodeGramRight G).toEuclideanLin n2, n2⟫_ℝ := by
          rw [twoNodeGramRight, toEuclideanLin_mul_apply]
      _ = lam := by rw [heig2, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          hn2, one_pow, mul_one]
  exact ⟨hdet, by rw [← hsq, Real.sqrt_sq (norm_nonneg u)]⟩

/-- Under pairwise linear independence of `(g_{0,0}, g_{0,1})` and `(g_{1,1}, g_{1,0})`, the
operator `twoNodeMatrix G` has rank `2`. -/
theorem finrank_range_twoNodeMatrix {G : DMatrix (Fin 2) (Fin 2) d}
    (h0 : LinearIndependent ℝ ![G 0 0, G 0 1]) (h1 : LinearIndependent ℝ ![G 1 1, G 1 0]) :
    Module.finrank ℝ (LinearMap.range (twoNodeMatrix G).toEuclideanLin) = 2 := by
  let L := (twoNodeMatrix G).toEuclideanLin
  have hrange_eq : LinearMap.range L = Submodule.span ℝ (Set.range ![G 0 0, G 0 1]) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩; rw [toEuclideanLin_twoNodeMatrix_apply]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; let u0 := G 1 1; let u1 := G 1 0
      have hu0 : ‖u0‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr (by simpa [u0] using h1.ne_zero (0 : Fin 2)))
      let c : ℝ := ⟪u0, u1⟫_ℝ / ‖u0‖ ^ 2; let w : EuclideanSpace ℝ (Fin d) := u1 - c • u0
      have hwo : ⟪u0, w⟫_ℝ = 0 := by simp [w, c, inner_sub_right, inner_smul_right, hu0]
      have hw_ne : w ≠ 0 := fun hw0 ↦ by
        have hrel : c • u0 + (-1 : ℝ) • u1 = 0 := by rw [sub_eq_zero.mp hw0]; module
        have hc0 := linearIndependent_iff'.mp h1 Finset.univ ![c, -1]
          (by simpa [Fin.sum_univ_two, u0, u1] using hrel) 1 (Finset.mem_univ 1); simp at hc0
      have hu1w : ⟪u1, w⟫_ℝ = ‖w‖ ^ 2 := by
        rw [show u1 = w + c • u0 by simp [w], inner_add_left, inner_smul_left,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, hwo, mul_zero, add_zero]
      have hg01 : G 0 1 ∈ LinearMap.range L := ⟨(-(‖w‖ ^ 2)⁻¹) • w, by
        rw [map_smul]; dsimp [L]; rw [toEuclideanLin_twoNodeMatrix_apply]
        change (-(‖w‖ ^ 2)⁻¹) • (⟪u0, w⟫_ℝ • G 0 0 - ⟪u1, w⟫_ℝ • G 0 1) = G 0 1
        rw [hwo, zero_smul, zero_sub, hu1w, smul_neg, neg_smul, neg_neg, smul_smul,
          inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne)), one_smul]⟩
      have hg00 : G 0 0 ∈ LinearMap.range L := by
        have himg : L u0 ∈ LinearMap.range L := ⟨u0, rfl⟩
        dsimp [L] at himg; rw [toEuclideanLin_twoNodeMatrix_apply] at himg
        change ⟪u0, u0⟫_ℝ • G 0 0 - ⟪u1, u0⟫_ℝ • G 0 1 ∈ LinearMap.range L at himg
        have hsum := Submodule.add_mem _ himg (Submodule.smul_mem _ ⟪u1, u0⟫_ℝ hg01)
        rw [sub_add_cancel, real_inner_self_eq_norm_sq] at hsum
        have hmem := Submodule.smul_mem _ (‖u0‖ ^ 2)⁻¹ hsum
        rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at hmem
      fin_cases k <;> assumption
  rw [hrange_eq, finrank_span_eq_card h0, Fintype.card_fin]
/-- Under pairwise linear independence, the nullspace of `twoNodeMatrix G` has dimension `d - 2`. -/
theorem finrank_ker_twoNodeMatrix {G : DMatrix (Fin 2) (Fin 2) d}
    (h0 : LinearIndependent ℝ ![G 0 0, G 0 1]) (h1 : LinearIndependent ℝ ![G 1 1, G 1 0]) :
    2 ≤ d ∧ Module.finrank ℝ (LinearMap.ker (twoNodeMatrix G).toEuclideanLin) = d - 2 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker (twoNodeMatrix G).toEuclideanLin
  rw [finrank_range_twoNodeMatrix h0 h1, finrank_euclideanSpace_fin] at hdim; omega

private lemma exists_unit_ker_of_finrank_range_le_two
    (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (u v : EuclideanSpace ℝ (Fin 3))
    (hrange : ∀ x, ∃ a b : ℝ, L x = a • u - b • v) :
    ∃ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 ∧ L x = 0 := by
  classical
  have hsub : LinearMap.range L ≤ Submodule.span ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin 3))) := by
    rintro _ ⟨x, rfl⟩; obtain ⟨a, b, hL⟩ := hrange x; rw [hL]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have hle : Module.finrank ℝ (LinearMap.range L) ≤ 2 := (Submodule.finrank_mono hsub).trans <|
    (finrank_span_le_card _).trans (by simpa using Finset.card_insert_le u {v})
  have hdim := LinearMap.finrank_range_add_finrank_ker L; rw [finrank_euclideanSpace_fin] at hdim
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  obtain ⟨⟨w, hw_ker⟩, hw_ne⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)).mp hpos
  have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hw_ne (Subtype.ext h)
  exact ⟨‖w‖⁻¹ • w, by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hwnorm],
    by rw [map_smul, LinearMap.mem_ker.mp hw_ker, smul_zero]⟩
/-- In `d = 3`, every `G` admits a unit normal `n2` giving `det = 0` for all `n1`. -/
theorem exists_unit_null_right_twoNode_dim3 (G : DMatrix (Fin 2) (Fin 2) 3) :
    ∃ n2 : EuclideanSpace ℝ (Fin 3), ‖n2‖ = 1 ∧ ∀ n1, (rowInnerOp G ![n1, n2]).det = 0 := by
  obtain ⟨n2, hn2, hker⟩ := exists_unit_ker_of_finrank_range_le_two
    (twoNodeMatrix G).toEuclideanLin (G 0 0) (G 0 1) fun v ↦
      ⟨_, _, toEuclideanLin_twoNodeMatrix_apply G v⟩
  exact ⟨n2, hn2, fun n1 ↦ by
    rw [det_rowInnerOp_twoNode]; change ⟪n1, (twoNodeMatrix G).toEuclideanLin n2⟫_ℝ = 0
    rw [hker, inner_zero_right]⟩
/-- In `d = 3`, every `G` admits a unit normal `n1` giving `det = 0` for all `n2`. -/
theorem exists_unit_null_left_twoNode_dim3 (G : DMatrix (Fin 2) (Fin 2) 3) :
    ∃ n1 : EuclideanSpace ℝ (Fin 3), ‖n1‖ = 1 ∧ ∀ n2, (rowInnerOp G ![n1, n2]).det = 0 := by
  obtain ⟨n1, hn1, hker⟩ := exists_unit_ker_of_finrank_range_le_two
    (twoNodeMatrix G)ᵀ.toEuclideanLin (G 1 1) (G 1 0) fun u ↦
      ⟨_, _, toEuclideanLin_transpose_twoNodeMatrix_apply G u⟩
  exact ⟨n1, hn1, fun n2 ↦ by
    rw [det_rowInnerOp_twoNode]; change ⟪n1, (twoNodeMatrix G).toEuclideanLin n2⟫_ℝ = 0
    rw [inner_toEuclideanLin_transpose, hker, inner_zero_left]⟩

end TwoBoundaryNodes

/-! ### 3. Three Boundary Nodes in 2D (`m_B = 3, d = 2`): Multiple Inequivalent Extrema -/

section ThreeBoundaryNodes2D

/-- Symmetric `3 × 3` planar $d$-matrix exhibiting two sign-flip-inequivalent global extrema. -/
def threeNodeExampleG : DMatrix (Fin 3) (Fin 3) 2 := Matrix.of fun i j ↦ match i, j with
  | 0, 0 | 1, 2 | 2, 1 => WithLp.toLp 2 ![1, 0]
  | 2, 2 | 0, 1 | 1, 0 => WithLp.toLp 2 ![0, 1]
  | _, _ => 0
/-- Planar unit normal vector `(cos α, sin α) ∈ EuclideanSpace ℝ (Fin 2)`. -/
def planarUnitNormal (α : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos α, Real.sin α]
/-- Unit Euclidean norm of `planarUnitNormal α`. -/
@[simp, grind =] theorem norm_planarUnitNormal (α : ℝ) : ‖planarUnitNormal α‖ = 1 := by
  have hsq : ‖planarUnitNormal α‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [planarUnitNormal, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]; exact Real.cos_sq_add_sin_sq α
  nlinarith [norm_nonneg (planarUnitNormal α)]

private lemma det_rowInnerOp_threeNodeExampleG_vec (M : DVec (Fin 3) 2) :
    (rowInnerOp threeNodeExampleG M).det = -(M 0 0 * M 1 0 * M 2 0 + M 0 1 * M 1 1 * M 2 1) := by
  rw [Matrix.det_fin_three]
  simp only [rowInnerOp_apply, threeNodeExampleG, Matrix.of_apply, PiLp.inner_apply,
    Fin.sum_univ_two, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, RCLike.inner_apply, RCLike.conj_to_real]; ring
private lemma one_sub_sq_planar_triple {x y : Fin 3 → ℝ} (h : ∀ i, x i ^ 2 + y i ^ 2 = 1) :
    1 - (x 0 * x 1 * x 2 + y 0 * y 1 * y 2) ^ 2 =
      (x 0 * x 1 * y 2 - y 0 * y 1 * x 2) ^ 2 + (x 0 * y 1) ^ 2 + (y 0 * x 1) ^ 2 := by
  calc 1 - (x 0 * x 1 * x 2 + y 0 * y 1 * y 2) ^ 2
      = (x 0 ^ 2 + y 0 ^ 2) * (x 1 ^ 2 + y 1 ^ 2) * (x 2 ^ 2 + y 2 ^ 2) -
          (x 0 * x 1 * x 2 + y 0 * y 1 * y 2) ^ 2 := by rw [h 0, h 1, h 2]; ring
    _ = (x 0 * x 1 * y 2 - y 0 * y 1 * x 2) ^ 2 +
          ((x 0 * y 1) ^ 2 + (y 0 * x 1) ^ 2) * (x 2 ^ 2 + y 2 ^ 2) := by ring
    _ = _ := by rw [h 2]; ring
private lemma abs_det_threeNodeExampleG_le_one {M : DVec (Fin 3) 2} (hM : ∀ i, ‖M i‖ = 1) :
    |(rowInnerOp threeNodeExampleG M).det| ≤ 1 := by
  rw [det_rowInnerOp_threeNodeExampleG_vec, abs_neg]
  have hsos := one_sub_sq_planar_triple (x := fun i ↦ M i 0) (y := fun i ↦ M i 1) fun i ↦ by
    have hsq : ‖M i‖ ^ 2 = 1 := by rw [hM i, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hsq : (M 0 0 * M 1 0 * M 2 0 + M 0 1 * M 1 1 * M 2 1) ^ 2 ≤ 1 ^ 2 := by
    nlinarith [sq_nonneg (M 0 0 * M 1 0 * M 2 1 - M 0 1 * M 1 1 * M 2 0),
      sq_nonneg (M 0 0 * M 1 1), sq_nonneg (M 0 1 * M 1 0)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq zero_le_one)
/-- Trigonometric formula `det = -(cos α₀ cos α₁ cos α₂ + sin α₀ sin α₁ sin α₂)`. -/
theorem det_rowInnerOp_threeNodeExampleG (α : Fin 3 → ℝ) :
    (rowInnerOp threeNodeExampleG (fun i ↦ planarUnitNormal (α i))).det =
      -(Real.cos (α 0) * Real.cos (α 1) * Real.cos (α 2) +
        Real.sin (α 0) * Real.sin (α 1) * Real.sin (α 2)) := by
  rw [det_rowInnerOp_threeNodeExampleG_vec]; simp [planarUnitNormal]
/-- Sharp global bound `|det(H(threeNodeExampleG, fun i ↦ planarUnitNormal (α i)))| ≤ 1`. -/
theorem abs_det_rowInnerOp_threeNodeExampleG_le_one (α : Fin 3 → ℝ) :
    |(rowInnerOp threeNodeExampleG (fun i ↦ planarUnitNormal (α i))).det| ≤ 1 :=
  abs_det_threeNodeExampleG_le_one fun i ↦ norm_planarUnitNormal (α i)

private lemma all_zero_of_planar_sos {a b : Fin 3 → ℝ} (hu : ∀ i, a i ^ 2 + b i ^ 2 = 1)
    (h1 : a 0 * b 1 = 0) (h2 : a 0 * a 1 * b 2 - b 0 * b 1 * a 2 = 0) (hb0 : b 0 = 0) :
    ∀ i, b i = 0 := by
  have ha0 : a 0 ≠ 0 := fun h ↦ by nlinarith [hu 0]
  have hb1 : b 1 = 0 := (mul_eq_zero.mp h1).resolve_left ha0
  have ha1 : a 1 ≠ 0 := fun h ↦ by nlinarith [hu 1]
  have hb2 : b 2 = 0 := by
    rw [hb0, hb1] at h2; simp only [zero_mul, sub_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero ha0 ha1)
  intro i; fin_cases i <;> assumption
private lemma sq_prod_of_unit_zero {a b : Fin 3 → ℝ} (hu : ∀ i, a i ^ 2 + b i ^ 2 = 1)
    (hb : ∀ i, b i = 0) : (a 0 * a 1 * a 2 + b 0 * b 1 * b 2) ^ 2 = 1 := by
  have ha : ∀ i, a i ^ 2 = 1 := fun i ↦ by have := hu i; rw [hb i] at this; linarith
  rw [hb 0, zero_mul, zero_mul, add_zero, mul_pow, mul_pow, ha 0, ha 1, ha 2, one_mul, one_mul]
/-- Equality `|det| = 1` holds iff `(∀ i, sin (α i) = 0) ∨ (∀ i, cos (α i) = 0)`. -/
theorem abs_det_rowInnerOp_threeNodeExampleG_eq_one_iff (α : Fin 3 → ℝ) :
    |(rowInnerOp threeNodeExampleG (fun i ↦ planarUnitNormal (α i))).det| = 1 ↔
      (∀ i : Fin 3, Real.sin (α i) = 0) ∨ (∀ i : Fin 3, Real.cos (α i) = 0) := by
  rw [det_rowInnerOp_threeNodeExampleG, abs_neg]
  let c : Fin 3 → ℝ := fun i ↦ Real.cos (α i); let s : Fin 3 → ℝ := fun i ↦ Real.sin (α i)
  let X := c 0 * c 1 * c 2 + s 0 * s 1 * s 2
  have hu : ∀ i, c i ^ 2 + s i ^ 2 = 1 := fun i ↦ Real.cos_sq_add_sin_sq (α i)
  rw [show Real.cos (α 0) * Real.cos (α 1) * Real.cos (α 2) +
    Real.sin (α 0) * Real.sin (α 1) * Real.sin (α 2) = X from rfl,
    show (|X| = 1) ↔ X ^ 2 = 1 from
      ⟨fun h ↦ by rw [← sq_abs, h, one_pow], fun h ↦ by nlinarith [abs_nonneg X, sq_abs X]⟩]
  constructor
  · intro hX; have hsos := one_sub_sq_planar_triple hu
    change 1 - X ^ 2 = _ at hsos; rw [hX, sub_self] at hsos
    let R := c 0 * c 1 * s 2 - s 0 * s 1 * c 2
    have hR := sq_nonneg R; have hA0 := sq_nonneg (c 0 * s 1); have hB0 := sq_nonneg (s 0 * c 1)
    have hC : R = 0 := sq_eq_zero_iff.mp (by linarith)
    have hA : c 0 * s 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hB : s 0 * c 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    by_cases hs0 : s 0 = 0
    · exact Or.inl (all_zero_of_planar_sos hu hA hC hs0)
    · have hc0 : c 0 = 0 := (mul_eq_zero.mp hA).resolve_right fun h ↦ by
        have hc1 : c 1 = 0 := (mul_eq_zero.mp hB).resolve_left hs0; nlinarith [hu 1]
      exact Or.inr (all_zero_of_planar_sos (fun i ↦ by linarith [hu i]) hB (by linarith) hc0)
  · rintro (hsin | hcos)
    · exact sq_prod_of_unit_zero hu hsin
    · dsimp only [X]; rw [add_comm]
      exact sq_prod_of_unit_zero (fun i ↦ by linarith [hu i]) hcos
/-- Two sign-flip-inequivalent global maximizers achieving `det = 1` on `{N | ∀ i, ‖N i‖ = 1}`. -/
theorem threeNodeExampleG_two_inequiv_extrema :
    let N₁ : DVec (Fin 3) 2 := fun i ↦ planarUnitNormal (![Real.pi, 0, 0] i)
    let N₂ : DVec (Fin 3) 2 :=
      fun i ↦ planarUnitNormal (![-(Real.pi / 2), Real.pi / 2, Real.pi / 2] i)
    (rowInnerOp threeNodeExampleG N₁).det = 1 ∧ (rowInnerOp threeNodeExampleG N₂).det = 1 ∧
      IsMaxOn (fun M : DVec (Fin 3) 2 ↦ (rowInnerOp threeNodeExampleG M).det)
        {M | ∀ i, ‖M i‖ = 1} N₁ ∧
      IsMaxOn (fun M : DVec (Fin 3) 2 ↦ (rowInnerOp threeNodeExampleG M).det)
        {M | ∀ i, ‖M i‖ = 1} N₂ ∧
      ¬ ∃ σ : Fin 3 → ℝ, N₂ = fun i ↦ σ i • N₁ i := by
  intro N₁ N₂
  have h1 : (rowInnerOp threeNodeExampleG N₁).det = 1 := by
    rw [det_rowInnerOp_threeNodeExampleG]; simp
  have h2 : (rowInnerOp threeNodeExampleG N₂).det = 1 := by
    rw [det_rowInnerOp_threeNodeExampleG]; simp
  refine ⟨h1, h2, fun M hM ↦ ?_, fun M hM ↦ ?_, fun ⟨σ, hσ⟩ ↦ ?_⟩
  · change (rowInnerOp threeNodeExampleG M).det ≤ (rowInnerOp threeNodeExampleG N₁).det
    rw [h1]; exact (abs_le.mp (abs_det_threeNodeExampleG_le_one hM)).2
  · change (rowInnerOp threeNodeExampleG M).det ≤ (rowInnerOp threeNodeExampleG N₂).det
    rw [h2]; exact (abs_le.mp (abs_det_threeNodeExampleG_le_one hM)).2
  · have hc := congrArg (fun M : DVec (Fin 3) 2 ↦ M 1 1) hσ; simp [N₁, N₂, planarUnitNormal] at hc

end ThreeBoundaryNodes2D

/-! ### 4. Schur-Complement Computation of Auxiliary Vectors and Initializers -/

section SchurComputation

variable {m d : ℕ} {ιB : Type*}

/-- Fixed-point iteration step updating `N` to `fun i ↦ ‖optAuxVec G N i‖⁻¹ • optAuxVec G N i`. -/
def optDirIterStep [Fintype ιB] [DecidableEq ιB] (G : DMatrix ιB ιB d) (N : DVec ιB d) :
    DVec ιB d := fun i ↦ ‖optAuxVec G N i‖⁻¹ • optAuxVec G N i
@[simp, grind =] theorem optDirIterStep_apply [Fintype ιB] [DecidableEq ιB] (G : DMatrix ιB ιB d)
    (N : DVec ιB d) (i : ιB) : optDirIterStep G N i = ‖optAuxVec G N i‖⁻¹ • optAuxVec G N i := by
  rfl
/-- Principal `m × m` submatrix `S_i` obtained from `H(G, N)` by deleting row `i` and column `i`. -/
def schurMinorMatrix (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d) (N : DVec (Fin (m + 1)) d)
    (i : Fin (m + 1)) : Matrix (Fin m) (Fin m) ℝ :=
  (rowInnerOp G N).submatrix i.succAbove i.succAbove
@[simp, grind =] theorem schurMinorMatrix_apply (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d)
    (N : DVec (Fin (m + 1)) d) (i : Fin (m + 1)) (j k : Fin m) :
    schurMinorMatrix G N i j k = ⟪G (i.succAbove j) (i.succAbove k), N (i.succAbove j)⟫_ℝ := by
  simp [schurMinorMatrix, rowInnerOp_apply]
/-- Column `m`-vector `c_i` obtained from column `i` of `H(G, N)` by removing entry `i`. -/
def schurColVec (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d) (N : DVec (Fin (m + 1)) d)
    (i : Fin (m + 1)) : Fin m → ℝ := fun j ↦ ⟪G (i.succAbove j) i, N (i.succAbove j)⟫_ℝ
@[simp, grind =] theorem schurColVec_apply (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d)
    (N : DVec (Fin (m + 1)) d) (i : Fin (m + 1)) (j : Fin m) :
    schurColVec G N i j = ⟪G (i.succAbove j) i, N (i.succAbove j)⟫_ℝ := by rfl
/-- Row `m`-vector `r_{i, η}` obtained from row `i` of `H(G, N_{i, η})` by removing entry `i`. -/
def schurRowVec (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d) (i : Fin (m + 1)) (η : Fin d) :
    Fin m → ℝ := fun j ↦ G i (i.succAbove j) η
@[simp, grind =] theorem schurRowVec_apply (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d)
    (i : Fin (m + 1)) (η : Fin d) (j : Fin m) :
    schurRowVec G i η j = G i (i.succAbove j) η := by rfl

/-- Bordered `2 × 2` block determinant representation of `t_{i, η}` with row/column `i` last. -/
theorem optAuxVec_apply_eq_fromBlocks_det (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d)
    (N : DVec (Fin (m + 1)) d) (i : Fin (m + 1)) (η : Fin d) : optAuxVec G N i η =
      (Matrix.fromBlocks (schurMinorMatrix G N i)
        (Matrix.of fun j (_ : Unit) ↦ schurColVec G N i j)
        (Matrix.of fun (_ : Unit) k ↦ schurRowVec G i η k)
        (Matrix.of fun (_ : Unit) (_ : Unit) ↦ G i i η)).det := by
  let e : Fin m ⊕ Unit ≃ Fin (m + 1) :=
    (Equiv.optionEquivSumPUnit (Fin m)).symm.trans (finSuccEquiv' i).symm
  have he_inl : ∀ j : Fin m, e (Sum.inl j) = i.succAbove j := fun j ↦ by simp [e]
  have he_inr : e (Sum.inr ()) = i := by simp [e]
  rw [optAuxVec_apply, ← Matrix.det_submatrix_equiv_self e]; congr 1; ext r s
  rcases r with j | ⟨⟩ <;> rcases s with k | ⟨⟩
  · simp [he_inl, rowInnerOp_apply, schurMinorMatrix_apply]
  · simp [he_inl, he_inr, rowInnerOp_apply, schurColVec_apply]
  · simp [he_inl, he_inr, rowInnerOp_apply, updateBasisVec_same,
      EuclideanSpace.inner_single_right, schurRowVec_apply]
  · simp [he_inr, rowInnerOp_apply, updateBasisVec_same, EuclideanSpace.inner_single_right]
/-- Schur-complement coordinate formula
`t_{i, η} = det(S_i) * (G i i η - r_{i, η} ⬝ᵥ (S_i⁻¹ *ᵥ c_i))` when `S_i` is nonsingular. -/
theorem optAuxVec_apply_eq_schur (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d)
    (N : DVec (Fin (m + 1)) d) (i : Fin (m + 1)) (η : Fin d)
    (hS : IsUnit (schurMinorMatrix G N i).det) : optAuxVec G N i η = (schurMinorMatrix G N i).det *
      (G i i η - schurRowVec G i η ⬝ᵥ ((schurMinorMatrix G N i)⁻¹ *ᵥ schurColVec G N i)) := by
  let _ : Invertible (schurMinorMatrix G N i) := (schurMinorMatrix G N i).invertibleOfIsUnitDet hS
  rw [optAuxVec_apply_eq_fromBlocks_det, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  congr 1; rw [Matrix.det_unique]
  simp only [PUnit.default_eq_unit, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact sub_right_inj.mpr Finset.sum_comm
/-- Explicit Schur-complement vector formula
`t_i = det(S_i) • (g_{i, i} - ∑ j, (S_i⁻¹ *ᵥ c_i)_j • g_{i, succAbove i j})`. -/
theorem optAuxVec_eq_schur (G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d)
    (N : DVec (Fin (m + 1)) d) (i : Fin (m + 1)) (hS : IsUnit (schurMinorMatrix G N i).det) :
    optAuxVec G N i = (schurMinorMatrix G N i).det •
      (G i i - ∑ j : Fin m,
        ((schurMinorMatrix G N i)⁻¹ *ᵥ schurColVec G N i) j • G i (i.succAbove j)) := by
  ext η; rw [optAuxVec_apply_eq_schur G N i η hS]
  simp only [PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    dotProduct, schurRowVec_apply]
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Diagonal heuristic initializer `n_i^{(0)} = ‖G i i‖⁻¹ • G i i`. -/
def diagInitNormal (G : DMatrix ιB ιB d) : DVec ιB d := fun i ↦ ‖G i i‖⁻¹ • G i i
@[simp, grind =] theorem diagInitNormal_apply (G : DMatrix ιB ιB d) (i : ιB) :
    diagInitNormal G i = ‖G i i‖⁻¹ • G i i := by rfl
/-- When `w = S_i⁻¹ *ᵥ c_i = 0` and `0 < det(S_i)`, `optDirIterStep G N i = diagInitNormal G i`. -/
theorem optDirIterStep_eq_diagInitNormal_of_zero_weights
    {G : DMatrix (Fin (m + 1)) (Fin (m + 1)) d} {N : DVec (Fin (m + 1)) d} {i : Fin (m + 1)}
    (hpos : 0 < (schurMinorMatrix G N i).det)
    (hw : (schurMinorMatrix G N i)⁻¹ *ᵥ schurColVec G N i = 0) :
    optDirIterStep G N i = diagInitNormal G i := by
  have ht : optAuxVec G N i = (schurMinorMatrix G N i).det • G i i := by
    rw [optAuxVec_eq_schur G N i (isUnit_iff_ne_zero.mpr hpos.ne'), hw]; simp
  rw [optDirIterStep_apply, ht, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul,
    diagInitNormal_apply, mul_inv, mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]
/-- Geometric heuristic initializer `n_i^{(0)} = ‖xB i - xRef‖⁻¹ • (xB i - xRef)`. -/
def geomInitNormal (xB : ιB → EuclideanSpace ℝ (Fin d)) (xRef : EuclideanSpace ℝ (Fin d)) :
    DVec ιB d := fun i ↦ ‖xB i - xRef‖⁻¹ • (xB i - xRef)
@[simp, grind =] theorem geomInitNormal_apply (xB : ιB → EuclideanSpace ℝ (Fin d))
    (xRef : EuclideanSpace ℝ (Fin d)) (i : ιB) :
    geomInitNormal xB xRef i = ‖xB i - xRef‖⁻¹ • (xB i - xRef) := by rfl
/-- Identification of `geomInitNormal xB xRef i` with `unitDir xRef (xB i)`. -/
theorem geomInitNormal_eq_unitDir (xB : ιB → EuclideanSpace ℝ (Fin d))
    (xRef : EuclideanSpace ℝ (Fin d)) (i : ιB) :
    geomInitNormal xB xRef i = unitDir xRef (xB i) := by rw [geomInitNormal_apply, unitDir_def]

end SchurComputation

end Papers.arxiv_2207_06725
