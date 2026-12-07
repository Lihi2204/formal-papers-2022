module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Per Lötstedt, Sonja Mathias, "Adaptive time integration of mechanical forces in center-based models
for biological cell populations", arXiv:2206.00339 (v3), https://arxiv.org/abs/2206.00339. Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Linearization, Spectral Stability, and Proliferation Eigenpairs

Linearization and spectral stability theory of center-based mechanical models (CBMs): pairwise and
full force Jacobians (`subJacobian`, `cbmJacobian`, `cbmFixedJacobian`) and rigid-body translation
nullspace; Euclidean forward-Euler stability on `nonposEigenspace` and Gershgorin lower bounds
`gershgorinMin`; DST-I spectrum of `cartesianBlock`; Weyl perturbation, exact 2D/3D proliferation
eigenpairs (`prolifBlock_spectral_2D`/`3D`, `prolifBlock_extremal_eigenvalues_2D`/`3D`), spectator
zero modes, and step-size bounds; and a concrete 3D cubic-force proliferation witness.

## Main declarations

- `subJacobian`, `hasFDerivAt_pairwiseForce_right`, `hasFDerivAt_pairwiseForce_left`,
  `subJacobian_mulVec_parallel`, `subJacobian_mulVec_orthogonal`, `cbmJacobian`,
  `cbmFixedJacobian`, `isSymm_cbmJacobian`, `cbmJacobian_mulVec_transVec`,
  `finrank_ker_cbmJacobian_ge`.
- `nonposEigenspace`, `forwardEuler_stable_on_nonposEigenspace`, `gershgorinMin`,
  `gershgorinMax`, `gershgorin_bounds_of_hasEigenvalue`, `gershgorinMin_le_minEigenvalue`,
  `gershgorin_timestep_le_spectral_timestep`.
- `cartesianBlock`, `cartesianBlock_eq_dstOneMatrix_mul_diagonal`,
  `minEigenvalue_smul_cartesianBlock`, `maxEigenvalue_smul_cartesianBlock`,
  `gershgorinMin_smul_cartesianBlock_eq`, `cartesianBlock_stability_timestep`.
- `weyl_eigenvalue_perturbation`, `prolifBlock`, `prolifMatrix`, `prolifBlock_spectral_3D`,
  `prolifBlock_spectral_2D`, `prolifBlock_extremal_eigenvalues_3D`,
  `prolifBlock_extremal_eigenvalues_2D`, `prolifBlock_mulVec_force`, `prolif_timestep_bound_iff`,
  `finrank_ker_prolifMatrix_ge`, `witness_prolif_3D_cubic`.

## Source correspondence

Formalizes results from Per Lötstedt and Sonja Mathias, `arXiv:2206.00339v3`:
- , , ,
  : `subJacobian`, `hasFDerivAt_pairwiseForce_*`, `subJacobian_mulVec_*`,
  `cbmJacobian`, `cbmFixedJacobian`, `isSymm_cbmJacobian`, `cbmJacobian_mulVec_transVec`,
  `finrank_ker_cbmJacobian_ge`.
- , , , ,
  , , : `nonposEigenspace`,
  `eigenvectorBasis_repr_forwardEuler`, `forwardEuler_stable_on_nonposEigenspace`, `gershgorinMin`,
  `gershgorinMax`, `gershgorin_bounds_of_hasEigenvalue`, `gershgorinMin_le_minEigenvalue`,
  `gershgorin_timestep_le_spectral_timestep`.
- , : `cartesianBlock`,
  `cartesianBlock_eq_dstOneMatrix_mul_diagonal`, `minEigenvalue_smul_cartesianBlock`,
  `maxEigenvalue_smul_cartesianBlock`, `gershgorinMin_smul_cartesianBlock_eq`,
  `cartesianBlock_stability_timestep`.
- , , ,
  , , ,
  : `weyl_eigenvalue_perturbation`, `prolifBlock`, `prolifMatrix`,
  `prolifBlock_mulVec_force`, `prolifBlock_spectral_3D`, `prolifBlock_spectral_2D`,
  `prolifBlock_extremal_eigenvalues_3D`, `prolifBlock_extremal_eigenvalues_2D`,
  `finrank_ker_prolifMatrix_ge`, `prolif_timestep_bound_iff`, `prolif_timestep_accuracy_dominated`,
  `witness_prolif_3D_cubic`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2206_00339

/-! ### 1. Pairwise Jacobian Submatrix, Fréchet Derivative, and Full Jacobian -/

section PairwiseAndFullJacobian

/-- Pairwise radial force Jacobian submatrix `A^{ij} = g' n nᵀ + (g / r) (I - n nᵀ)`. -/
def subJacobian {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  gp • Matrix.vecMulVec n n + g_div_r • (1 - Matrix.vecMulVec n n)
theorem subJacobian_def {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    subJacobian n gp g_div_r =
      gp • Matrix.vecMulVec n n + g_div_r • (1 - Matrix.vecMulVec n n) := rfl
@[simp, grind =]
theorem subJacobian_apply {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) (k l : Fin d) :
    subJacobian n gp g_div_r k l =
      gp * (n k * n l) + g_div_r * ((if k = l then 1 else 0) - n k * n l) := by
  simp [subJacobian_def, Matrix.one_apply, Matrix.vecMulVec_apply]
/-- `subJacobian n gp g_div_r` is symmetric. -/
theorem isSymm_subJacobian {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    (subJacobian n gp g_div_r).IsSymm :=
  Matrix.IsSymm.ext fun k l ↦ by simp only [subJacobian_apply, mul_comm (n l), eq_comm (a := l)]
/-- `subJacobian n gp g_div_r` is Hermitian. -/
theorem isHermitian_subJacobian {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    (subJacobian n gp g_div_r).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_subJacobian n gp g_div_r)
@[simp]
theorem subJacobian_neg_dir {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    subJacobian (-n) gp g_div_r = subJacobian n gp g_div_r := by
  ext k l; simp [subJacobian_apply]
private lemma vecMulVec_mulVec_eq {d : ℕ} (n w : Fin d → ℝ) :
    Matrix.vecMulVec n n *ᵥ w = dotProduct n w • n := by
  ext k; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
/-- Action of `subJacobian` on an arbitrary vector `w`. -/
theorem subJacobian_mulVec {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) (w : Fin d → ℝ) :
    subJacobian n gp g_div_r *ᵥ w = ((gp - g_div_r) * dotProduct n w) • n + g_div_r • w := by
  rw [subJacobian_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_eq]
  ext k; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
/-- Action of `subJacobian` along a unit direction `n`: `A^{ij} n = g' n`. -/
theorem subJacobian_mulVec_self {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    (gp g_div_r : ℝ) : subJacobian n gp g_div_r *ᵥ n = gp • n := by
  rw [subJacobian_mulVec, hn, mul_one]
  ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- Action of `subJacobian` on a vector orthogonal to `n`: `A^{ij} m = (g / r) m`. -/
theorem subJacobian_mulVec_of_dotProduct_eq_zero {d : ℕ} {n m : Fin d → ℝ}
    (hm : dotProduct n m = 0) (gp g_div_r : ℝ) : subJacobian n gp g_div_r *ᵥ m = g_div_r • m := by
  rw [subJacobian_mulVec, hm, mul_zero, zero_smul, zero_add]
/-- Parallel perturbation response: for `n ⬝ᵥ n = 1`, `A^{ij} (δ n) = (g' δ) n`. -/
theorem subJacobian_mulVec_parallel {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    (gp g_div_r δ : ℝ) : subJacobian n gp g_div_r *ᵥ (δ • n) = (gp * δ) • n := by
  rw [Matrix.mulVec_smul, subJacobian_mulVec_self hn, smul_smul, mul_comm]
/-- Orthogonal perturbation response: for `n ⬝ᵥ n = 1`,
`A^{ij} (δ (I - n nᵀ) e) = ((g / r) δ) (I - n nᵀ) e`. -/
theorem subJacobian_mulVec_orthogonal {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    (gp g_div_r δ : ℝ) (e : Fin d → ℝ) :
    subJacobian n gp g_div_r *ᵥ (δ • ((1 - Matrix.vecMulVec n n) *ᵥ e)) =
      (g_div_r * δ) • ((1 - Matrix.vecMulVec n n) *ᵥ e) := by
  have horth : dotProduct n ((1 - Matrix.vecMulVec n n) *ᵥ e) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, vecMulVec_mulVec_eq, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hn, mul_one, sub_self]
  rw [Matrix.mulVec_smul, subJacobian_mulVec_of_dotProduct_eq_zero horth, smul_smul, mul_comm]

private lemma hasFDerivAt_norm_euclidean {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have hr_ne : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * ‖v‖)) (‖v‖ ^ 2) := by
    simpa only [Real.sqrt_sq (norm_nonneg v)] using Real.hasDerivAt_sqrt (pow_ne_zero 2 hr_ne)
  have hcomp := hsqrt.comp_hasFDerivAt v (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hlin : (1 / (2 * ‖v‖)) • (2 • innerSL ℝ v) = ‖v‖⁻¹ • innerSL ℝ v := by
    ext w
    change (1 / (2 * ‖v‖)) * ((2 : ℕ) • innerSL ℝ v w) = ‖v‖⁻¹ * innerSL ℝ v w
    rw [nsmul_eq_mul, Nat.cast_ofNat]; field_simp [hr_ne]
  have hfn : (Real.sqrt ∘ fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) =
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖) := by
    ext w; simp [Real.sqrt_sq (norm_nonneg w)]
  rw [hfn, hlin] at hcomp; exact hcomp

/-- Exact Fréchet derivative of the radial pairwise force map `v ↦ (g ‖v‖ / ‖v‖) • v` at any
nonzero separation vector `v ≠ 0`. -/
theorem hasFDerivAt_radialForce {d : ℕ} {g : ℝ → ℝ} {gp : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) (hg : HasDerivAt g gp ‖v‖) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (g ‖w‖ / ‖w‖) • w)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (subJacobian (fun l ↦ (‖v‖⁻¹ • v) l) gp (g ‖v‖ / ‖v‖))) v := by
  have hr_ne : ‖v‖ ≠ 0 := (norm_pos_iff.mpr hv).ne'
  have hdiv : HasDerivAt (fun ρ : ℝ ↦ g ρ / ρ) ((gp * ‖v‖ - g ‖v‖ * 1) / ‖v‖ ^ 2) ‖v‖ :=
    hg.div (hasDerivAt_id ‖v‖) hr_ne
  have hprod := (hdiv.comp_hasFDerivAt v (hasFDerivAt_norm_euclidean hv)).smul (hasFDerivAt_id v)
  have hlin :
      ((fun ρ ↦ g ρ / ρ) ∘ norm) v • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          (((gp * ‖v‖ - g ‖v‖ * 1) / ‖v‖ ^ 2) • (‖v‖⁻¹ • innerSL ℝ v)).smulRight (id v) =
        Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
          (subJacobian (fun l ↦ (‖v‖⁻¹ • v) l) gp (g ‖v‖ / ‖v‖)) := by
    ext w l
    have hdot : dotProduct (fun k ↦ (‖v‖⁻¹ • v) k) (WithLp.ofLp w) = ‖v‖⁻¹ * ⟪v, w⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      simp only [dotProduct, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    change (g ‖v‖ / ‖v‖) * w l +
        (((gp * ‖v‖ - g ‖v‖ * 1) / ‖v‖ ^ 2) * (‖v‖⁻¹ * ⟪v, w⟫)) * v l =
      (subJacobian (fun k ↦ (‖v‖⁻¹ • v) k) gp (g ‖v‖ / ‖v‖) *ᵥ WithLp.ofLp w) l
    rw [subJacobian_mulVec, hdot]
    simp only [Pi.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr_ne]; ring
  rw [hlin] at hprod
  exact hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Exact Fréchet derivative of the pairwise radial force `z ↦ (g ‖z - x‖ / ‖z - x‖) • (z - x)`
with respect to the second cell position at `y ≠ x`. -/
theorem hasFDerivAt_pairwiseForce_right {d : ℕ} {g : ℝ → ℝ} {gp : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) (hg : HasDerivAt g gp ‖y - x‖) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (g ‖z - x‖ / ‖z - x‖) • (z - x))
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (subJacobian (fun l ↦ (‖y - x‖⁻¹ • (y - x)) l) gp (g ‖y - x‖ / ‖y - x‖))) y := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - x)
      (ContinuousLinearMap.id ℝ _) y := hasFDerivAt_sub_const x
  have hcomp := (hasFDerivAt_radialForce (sub_ne_zero.mpr hxy.symm) hg).comp y hsub
  have hfn : ((fun w : EuclideanSpace ℝ (Fin d) ↦ (g ‖w‖ / ‖w‖) • w) ∘ fun z ↦ z - x) =
      fun z ↦ (g ‖z - x‖ / ‖z - x‖) • (z - x) := rfl
  rw [ContinuousLinearMap.comp_id, hfn] at hcomp; exact hcomp

/-- Exact Fréchet derivative of the pairwise radial force `z ↦ (g ‖y - z‖ / ‖y - z‖) • (y - z)`
with respect to the first cell position at `x ≠ y`, equal to `-A^{ij}`. -/
theorem hasFDerivAt_pairwiseForce_left {d : ℕ} {g : ℝ → ℝ} {gp : ℝ}
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) (hg : HasDerivAt g gp ‖y - x‖) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (g ‖y - z‖ / ‖y - z‖) • (y - z))
      (-Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (subJacobian (fun l ↦ (‖y - x‖⁻¹ • (y - x)) l) gp (g ‖y - x‖ / ‖y - x‖))) x := by
  have hsub : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ y - z)
      (-ContinuousLinearMap.id ℝ _) x := by
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).const_sub y
    have hfun : (fun z : EuclideanSpace ℝ (Fin d) ↦ y - id z) = fun z ↦ y - z := rfl
    simpa only [hfun] using h
  have hcomp := (hasFDerivAt_radialForce (sub_ne_zero.mpr hxy.symm) hg).comp x hsub
  have hfn : ((fun w : EuclideanSpace ℝ (Fin d) ↦ (g ‖w‖ / ‖w‖) • w) ∘ fun z ↦ y - z) =
      fun z ↦ (g ‖y - z‖ / ‖y - z‖) • (y - z) := rfl
  rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, hfn] at hcomp; exact hcomp

/-- Full free-cell Jacobian matrix `A ∈ ℝ^{(N d) × (N d)}` assembled from pairwise `d × d` blocks
`A^{ij}` (`i : Fin N`, `j : Fin (N + N₀)`), with diagonal blocks `-∑_{j ≠ i} A^{ij}` and
off-diagonal blocks `A^{ij}`. -/
def cbmJacobian {d N N₀ : ℕ} (Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then -(∑ j : Fin (N + N₀), if j.1 = p.1.1 then 0 else Aij p.1 j p.2 q.2)
    else Aij p.1 (Fin.castAdd N₀ q.1) p.2 q.2
theorem cbmJacobian_def {d N N₀ : ℕ} (Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ) :
    cbmJacobian Aij = Matrix.of fun p q ↦
      if p.1 = q.1 then -(∑ j : Fin (N + N₀), if j.1 = p.1.1 then 0 else Aij p.1 j p.2 q.2)
      else Aij p.1 (Fin.castAdd N₀ q.1) p.2 q.2 := rfl
@[simp, grind =]
theorem cbmJacobian_apply {d N N₀ : ℕ} (Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ)
    (p q : Fin N × Fin d) : cbmJacobian Aij p q =
      if p.1 = q.1 then -(∑ j : Fin (N + N₀), if j.1 = p.1.1 then 0 else Aij p.1 j p.2 q.2)
      else Aij p.1 (Fin.castAdd N₀ q.1) p.2 q.2 := rfl
/-- Fixed-cell Jacobian matrix `A_F ∈ ℝ^{(N d) × (N₀ d)}` for stationary cells `N + j`. -/
def cbmFixedJacobian {d N N₀ : ℕ} (Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin N × Fin d) (Fin N₀ × Fin d) ℝ :=
  Matrix.of fun p q ↦ Aij p.1 (Fin.natAdd N q.1) p.2 q.2
theorem cbmFixedJacobian_def {d N N₀ : ℕ}
    (Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ) :
    cbmFixedJacobian Aij = Matrix.of fun p q ↦ Aij p.1 (Fin.natAdd N q.1) p.2 q.2 := rfl
@[simp, grind =]
theorem cbmFixedJacobian_apply {d N N₀ : ℕ}
    (Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ)
    (p : Fin N × Fin d) (q : Fin N₀ × Fin d) :
    cbmFixedJacobian Aij p q = Aij p.1 (Fin.natAdd N q.1) p.2 q.2 := rfl
/-- Symmetry of `cbmJacobian Aij` under block and pair symmetry. -/
theorem isSymm_cbmJacobian {d N N₀ : ℕ}
    {Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ}
    (hblock : ∀ i j, (Aij i j).IsSymm)
    (hpair : ∀ i j : Fin N, i ≠ j → Aij i (Fin.castAdd N₀ j) = Aij j (Fin.castAdd N₀ i)) :
    (cbmJacobian Aij).IsSymm := by
  refine Matrix.IsSymm.ext fun p q ↦ ?_; simp only [cbmJacobian_apply]
  by_cases h : p.1 = q.1
  · simp only [h, ↓reduceIte]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs
    · rfl
    · exact (hblock q.1 j).apply p.2 q.2
  · have h' : q.1 ≠ p.1 := Ne.symm h
    simp only [h, h', ↓reduceIte, hpair q.1 p.1 h']
    exact (hblock p.1 (Fin.castAdd N₀ q.1)).apply p.2 q.2
/-- Hermiticity of `cbmJacobian Aij` under block and pair symmetry. -/
theorem isHermitian_cbmJacobian {d N N₀ : ℕ}
    {Aij : Fin N → Fin (N + N₀) → Matrix (Fin d) (Fin d) ℝ}
    (hblock : ∀ i j, (Aij i j).IsSymm)
    (hpair : ∀ i j : Fin N, i ≠ j → Aij i (Fin.castAdd N₀ j) = Aij j (Fin.castAdd N₀ i)) :
    (cbmJacobian Aij).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_cbmJacobian hblock hpair)
/-- Rigid-body translation vector repeating `v : Fin d → ℝ` on every cell `i : Fin N`. -/
def transVec {d N : ℕ} (v : Fin d → ℝ) : Fin N × Fin d → ℝ := fun p ↦ v p.2
theorem transVec_def {d N : ℕ} (v : Fin d → ℝ) : transVec (N := N) v = fun p ↦ v p.2 := rfl
@[simp, grind =]
theorem transVec_apply {d N : ℕ} (v : Fin d → ℝ) (p : Fin N × Fin d) :
    transVec (N := N) v p = v p.2 := rfl

/-- Rigid-body translation invariance: with `N₀ = 0`, every `transVec v` lies in the nullspace
of `cbmJacobian Aij`. -/
theorem cbmJacobian_mulVec_transVec {d N : ℕ}
    (Aij : Fin N → Fin (N + 0) → Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    cbmJacobian Aij *ᵥ transVec v = 0 := by
  ext ⟨i, k⟩
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type, cbmJacobian_apply,
    transVec_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hbij : (∑ j : Fin (N + 0), ∑ l : Fin d,
        (if j.1 = i.1 then (0 : ℝ) else Aij i j k l) * v l) =
      ∑ j : Fin N, if j = i then 0 else ∑ l : Fin d, Aij i (Fin.castAdd 0 j) k l * v l := by
    refine Fintype.sum_equiv (finCongr (Nat.add_zero N)) _ _ fun j ↦ ?_
    have hcast : Fin.castAdd 0 (finCongr (Nat.add_zero N) j) = j := Fin.ext rfl
    have hval : (finCongr (Nat.add_zero N) j = i) ↔ j.1 = i.1 := by simp [Fin.ext_iff]
    by_cases hji : j.1 = i.1
    · rw [Finset.sum_eq_zero fun l _ ↦ by rw [ite_eq_left_iff.mpr (by omega), zero_mul],
        ite_eq_left_iff.mpr fun h ↦ absurd (hval.mpr hji) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (hval.not.mpr hji), hcast]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
  have hdiag : (∑ l : Fin d, (if i = i then -(∑ j : Fin (N + 0), if j.1 = i.1 then 0 else
      Aij i j k l) else Aij i (Fin.castAdd 0 i) k l) * v l) =
      -(∑ j ∈ Finset.univ.erase i, ∑ l : Fin d, Aij i (Fin.castAdd 0 j) k l * v l) := by
    simp only [↓reduceIte, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]; rw [Finset.sum_comm]
    congr 1; rw [hbij, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h
      (Finset.mem_erase.mp hj).1
  have hoff : (∑ j ∈ Finset.univ.erase i, ∑ l : Fin d, (if i = j then -(∑ m : Fin (N + 0),
      if m.1 = i.1 then 0 else Aij i m k l) else Aij i (Fin.castAdd 0 j) k l) * v l) =
      ∑ j ∈ Finset.univ.erase i, ∑ l : Fin d, Aij i (Fin.castAdd 0 j) k l * v l :=
    Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun l _ ↦ by
      have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1; simp [hne]
  rw [hdiag, hoff, neg_add_cancel]

/-- With `N > 0` free cells and `N₀ = 0`, the nullspace and `0`-eigenspace of `cbmJacobian Aij`
have dimension at least `d`. -/
theorem finrank_ker_cbmJacobian_ge {d N : ℕ} (hN : 0 < N)
    (Aij : Fin N → Fin (N + 0) → Matrix (Fin d) (Fin d) ℝ) :
    d ≤ Module.finrank ℝ (LinearMap.ker (cbmJacobian Aij).toLin') ∧
    d ≤ Module.finrank ℝ (Module.End.eigenspace (cbmJacobian Aij).toLin' 0) := by
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin N × Fin d → ℝ) :=
    { toFun := transVec, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hf_inj : Function.Injective f := fun _ _ huv ↦
    funext fun l ↦ congr_fun huv (⟨0, hN⟩, l)
  have hrange_le : LinearMap.range f ≤ LinearMap.ker (cbmJacobian Aij).toLin' := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]; exact cbmJacobian_mulVec_transVec Aij v
  have hfin : d ≤ Module.finrank ℝ (LinearMap.ker (cbmJacobian Aij).toLin') := by
    calc d = Module.finrank ℝ (Fin d → ℝ) := by simp
      _ = Module.finrank ℝ (LinearMap.range f) := (LinearMap.finrank_range_of_inj hf_inj).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker (cbmJacobian Aij).toLin') :=
        Submodule.finrank_mono hrange_le
  refine ⟨hfin, ?_⟩; rw [Module.End.eigenspace_zero]; exact hfin

end PairwiseAndFullJacobian

/-! ### 2. Spectral Stability and Gershgorin Lower Bounds -/

section SpectralStabilityAndGershgorin

variable {ι : Type*} [Fintype ι]

/-- Negating a real symmetric matrix sends its smallest eigenvalue to `-λ_max(A)`. -/
theorem minEigenvalue_neg [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    hA.neg.minEigenvalue = -hA.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have h := hA.neg.minEigenvalue_mul_dotProduct_le v
    rw [Matrix.neg_mulVec, heig, dotProduct_neg, dotProduct_smul, smul_eq_mul, hv1, mul_one,
      mul_one] at h; exact h
  · refine hA.neg.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_mul]
    exact neg_le_neg (hA.dotProduct_mulVec_le_maxEigenvalue_mul c)

/-- Negating a real symmetric matrix sends its largest eigenvalue to `-λ_min(A)`. -/
theorem maxEigenvalue_neg [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    hA.neg.maxEigenvalue = -hA.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine hA.neg.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [Matrix.neg_mulVec, dotProduct_neg, neg_mul]
    exact neg_le_neg (hA.minEigenvalue_mul_dotProduct_le c)
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have h := hA.neg.dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [Matrix.neg_mulVec, heig, dotProduct_neg, dotProduct_smul, smul_eq_mul, hv1, mul_one,
      mul_one] at h; exact h

section DecidableSpectral

variable [DecidableEq ι]

private lemma eigenvectorBasis_repr_toEuclideanCLM {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x : EuclideanSpace ℝ ι) (k : ι) :
    hA.eigenvectorBasis.repr (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x) k =
      hA.eigenvalues k * hA.eigenvectorBasis.repr x k := by
  rw [hA.eigenvectorBasis.repr_apply_apply, hA.eigenvectorBasis.repr_apply_apply,
    Matrix.inner_toEuclideanCLM, ← hA.isSymm.dotProduct_mulVec_comm, hA.mulVec_eigenvectorBasis,
    dotProduct_smul, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct_comm]

/-- Every real eigenvalue `μ` with a nonzero eigenvector `v` appears in `hA.eigenvalues`. -/
theorem exists_eigenvalues_eq_of_mulVec_eq_smul {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {μ : ℝ} {v : ι → ℝ} (hv : v ≠ 0) (heig : A *ᵥ v = μ • v) :
    ∃ j : ι, hA.eigenvalues j = μ := by
  let b := hA.eigenvectorBasis; let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hx : x ≠ 0 := fun h0 ↦ hv (congr_arg WithLp.ofLp h0)
  have hrepr_ne : b.repr x ≠ 0 := fun h0 ↦ hx (b.repr.injective (by simpa using h0))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h ↦ hrepr_ne (PiLp.ext fun k ↦ congr_fun h k))
  have hcoord := eigenvectorBasis_repr_toEuclideanCLM hA x j
  have hcoord' : b.repr (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x) j = μ * b.repr x j := by
    have hAx : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x = μ • x := by
      ext k; simpa [x] using congr_fun heig k
    rw [hAx, map_smul, PiLp.smul_apply, smul_eq_mul]
  exact ⟨j, mul_right_cancel₀ hj (hcoord.symm.trans hcoord')⟩

/-- On nonempty `ι`, `minEigenvalue` equals the last entry of `eigenvalues₀`. -/
theorem minEigenvalue_eq_eigenvalues₀_last [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.isSymm.minEigenvalue =
      hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := by
  let kLast : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine le_antisymm ?_ ?_
  · have heig := hA.mulVec_eigenvectorBasis (e kLast)
    rw [hA.eigenvalues_apply_equivOfCardEq] at heig
    have hv : (⇑(hA.eigenvectorBasis (e kLast)) : ι → ℝ) ≠ 0 :=
      fun h0 ↦ hA.eigenvectorBasis.orthonormal.ne_zero (e kLast) (PiLp.ext fun i ↦ congr_fun h0 i)
    exact (hA.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  · obtain ⟨v, hv1, heig⟩ := hA.isSymm.exists_unit_eigenvector_minEigenvalue
    obtain ⟨j, hj⟩ := exists_eigenvalues_eq_of_mulVec_eq_smul hA
      (fun h0 ↦ by simp [h0] at hv1) heig
    have hle : e.symm j ≤ kLast := by
      change (e.symm j).1 ≤ Fintype.card ι - 1; have := (e.symm j).2; omega
    have hanti := hA.eigenvalues₀_antitone hle
    have hval : hA.eigenvalues₀ (e.symm j) = hA.isSymm.minEigenvalue := by
      simp only [← hj, Matrix.IsHermitian.eigenvalues, e]
    linarith

/-- On nonempty `ι`, `maxEigenvalue` equals the zeroth entry of `eigenvalues₀`. -/
theorem maxEigenvalue_eq_eigenvalues₀_zero [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.isSymm.maxEigenvalue = hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  let kZero : Fin (Fintype.card ι) := ⟨0, Fintype.card_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.isSymm.exists_unit_eigenvector_maxEigenvalue
    obtain ⟨j, hj⟩ := exists_eigenvalues_eq_of_mulVec_eq_smul hA
      (fun h0 ↦ by simp [h0] at hv1) heig
    have hanti := hA.eigenvalues₀_antitone (Fin.zero_le (e.symm j) : kZero ≤ e.symm j)
    have hval : hA.eigenvalues₀ (e.symm j) = hA.isSymm.maxEigenvalue := by
      simp only [← hj, Matrix.IsHermitian.eigenvalues, e]
    change hA.eigenvalues₀ kZero ≥ hA.eigenvalues₀ (e.symm j) at hanti; linarith
  · have heig := hA.mulVec_eigenvectorBasis (e kZero)
    rw [hA.eigenvalues_apply_equivOfCardEq] at heig
    have hv : (⇑(hA.eigenvectorBasis (e kZero)) : ι → ℝ) ≠ 0 :=
      fun h0 ↦ hA.eigenvectorBasis.orthonormal.ne_zero (e kZero) (PiLp.ext fun i ↦ congr_fun h0 i)
    exact (hA.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2

/-- The non-positive eigenspace `Q_-` spanned by all basis eigenvectors with `λ_k ≤ 0`. -/
noncomputable def nonposEigenspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    Submodule ℝ (EuclideanSpace ℝ ι) :=
  Submodule.span ℝ {v | ∃ k : ι, hA.eigenvalues k ≤ 0 ∧ v = hA.eigenvectorBasis k}

theorem nonposEigenspace_def {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    nonposEigenspace hA =
      Submodule.span ℝ {v | ∃ k : ι, hA.eigenvalues k ≤ 0 ∧ v = hA.eigenvectorBasis k} := rfl

/-- Membership in `nonposEigenspace hA` iff all strictly positive eigenmode coordinates vanish. -/
theorem mem_nonposEigenspace_iff {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (v : EuclideanSpace ℝ ι) :
    v ∈ nonposEigenspace hA ↔ ∀ k : ι, 0 < hA.eigenvalues k → hA.eigenvectorBasis.repr v k = 0 := by
  let b := hA.eigenvectorBasis
  constructor
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨k₀, hk₀, rfl⟩ k hk
      have hne : k ≠ k₀ := fun h ↦ by subst h; linarith
      rw [b.repr_self, PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · intro k _; simp
    · intro x y _ _ hx hy k hk; simp [hx k hk, hy k hk]
    · intro c x _ hx k hk; simp [hx k hk]
  · intro hv; rw [← b.sum_repr' v]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    by_cases hk : hA.eigenvalues k ≤ 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
    · have hz : ⟪b k, v⟫ = 0 := by simpa only [← b.repr_apply_apply] using hv k (lt_of_not_ge hk)
      rw [hz, zero_smul]; exact Submodule.zero_mem _

/-- Spectral coordinate update: `(1 + Δt A)` multiplies mode `k` by `1 + Δt λ_k`. -/
theorem eigenvectorBasis_repr_forwardEuler {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (Δt : ℝ) (v : EuclideanSpace ℝ ι) (k : ι) :
    hA.eigenvectorBasis.repr ((1 + Δt • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) v) k =
      (1 + Δt * hA.eigenvalues k) * hA.eigenvectorBasis.repr v k := by
  have h1 : (1 + Δt • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) v =
      v + Δt • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A v := rfl
  rw [h1, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    eigenvectorBasis_repr_toEuclideanCLM hA v k]; ring

/-- Forward Euler Euclidean stability on `nonposEigenspace hA` under `-2 ≤ Δt λ_k ≤ 0`. -/
theorem forwardEuler_stable_on_nonposEigenspace {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hstab : ∀ k : ι, hA.eigenvalues k ≤ 0 → -2 ≤ Δt * hA.eigenvalues k)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ nonposEigenspace hA) :
    ‖(1 + Δt • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) v‖ ≤ ‖v‖ := by
  let b := hA.eigenvectorBasis
  have hsq : ‖(1 + Δt • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← b.repr.norm_map, ← b.repr.norm_map v, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [eigenvectorBasis_repr_forwardEuler hA Δt v k]
    by_cases hk : hA.eigenvalues k ≤ 0
    · have h1 : -1 ≤ 1 + Δt * hA.eigenvalues k := by linarith [hstab k hk]
      have h2 : 1 + Δt * hA.eigenvalues k ≤ 1 := by nlinarith
      have hsq1 : (1 + Δt * hA.eigenvalues k) ^ 2 ≤ 1 := by nlinarith
      rw [mul_pow]; nlinarith [sq_nonneg (b.repr v k)]
    · rw [(mem_nonposEigenspace_iff hA v).mp hv k (lt_of_not_ge hk), mul_zero]
  exact le_of_sq_le_sq hsq (norm_nonneg v)

/-- Non-positive spectral energy contraction for an arbitrary vector `v`. -/
theorem forwardEuler_stable_nonpos_coords {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hstab : ∀ k : ι, hA.eigenvalues k ≤ 0 → -2 ≤ Δt * hA.eigenvalues k)
    (v : EuclideanSpace ℝ ι) :
    ∑ k with hA.eigenvalues k ≤ 0,
        (hA.eigenvectorBasis.repr
          ((1 + Δt • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) v) k) ^ 2 ≤
      ∑ k with hA.eigenvalues k ≤ 0, (hA.eigenvectorBasis.repr v k) ^ 2 := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkle : hA.eigenvalues k ≤ 0 := (Finset.mem_filter.mp hk).2
  rw [eigenvectorBasis_repr_forwardEuler hA Δt v k, mul_pow]
  have h1 : -1 ≤ 1 + Δt * hA.eigenvalues k := by linarith [hstab k hkle]
  have h2 : 1 + Δt * hA.eigenvalues k ≤ 1 := by nlinarith
  have hsq1 : (1 + Δt * hA.eigenvalues k) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg (hA.eigenvectorBasis.repr v k)]

/-- Gershgorin lower bound `min_k (A_{kk} - ∑_{m ≠ k} |A_{km}|)` on the eigenvalues of `A`. -/
noncomputable def gershgorinMin [Nonempty ι] (A : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k ↦ A k k - A.offDiagRowSum k
theorem gershgorinMin_def [Nonempty ι] (A : Matrix ι ι ℝ) :
    gershgorinMin A = Finset.univ.inf' Finset.univ_nonempty fun k ↦ A k k - A.offDiagRowSum k := rfl
theorem gershgorinMin_eq_inf'_sub_abs [Nonempty ι] (A : Matrix ι ι ℝ) :
    gershgorinMin A = Finset.univ.inf' Finset.univ_nonempty
      fun k ↦ A k k - ∑ m ∈ Finset.univ.erase k, |A k m| := by
  simp only [gershgorinMin_def, Matrix.offDiagRowSum_def, Real.norm_eq_abs]
/-- Gershgorin upper bound `max_k (A_{kk} + ∑_{m ≠ k} |A_{km}|)` on the eigenvalues of `A`. -/
noncomputable def gershgorinMax [Nonempty ι] (A : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ A k k + A.offDiagRowSum k
theorem gershgorinMax_def [Nonempty ι] (A : Matrix ι ι ℝ) :
    gershgorinMax A = Finset.univ.sup' Finset.univ_nonempty fun k ↦ A k k + A.offDiagRowSum k := rfl
theorem gershgorinMax_eq_sup'_add_abs [Nonempty ι] (A : Matrix ι ι ℝ) :
    gershgorinMax A = Finset.univ.sup' Finset.univ_nonempty
      fun k ↦ A k k + ∑ m ∈ Finset.univ.erase k, |A k m| := by
  simp only [gershgorinMax_def, Matrix.offDiagRowSum_def, Real.norm_eq_abs]
/-- Every real eigenvalue `μ` of `A` lies in `[gershgorinMin A, gershgorinMax A]`. -/
theorem gershgorin_bounds_of_hasEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue A.toLin' μ) :
    gershgorinMin A ≤ μ ∧ μ ≤ gershgorinMax A := by
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hμ; rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hk
  have hlo : gershgorinMin A ≤ A k k - A.offDiagRowSum k :=
    Finset.inf'_le (f := fun j ↦ A j j - A.offDiagRowSum j) (Finset.mem_univ k)
  have hhi : A k k + A.offDiagRowSum k ≤ gershgorinMax A :=
    Finset.le_sup' (f := fun j ↦ A j j + A.offDiagRowSum j) (Finset.mem_univ k)
  rw [Matrix.offDiagRowSum_def] at hlo hhi; exact ⟨by linarith, by linarith⟩
/-- Every spectral eigenvalue `hA.eigenvalues k` lies in `[gershgorinMin A, gershgorinMax A]`. -/
theorem gershgorin_bounds_eigenvalues [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : ι) : gershgorinMin A ≤ hA.eigenvalues k ∧ hA.eigenvalues k ≤ gershgorinMax A := by
  have hv : (⇑(hA.eigenvectorBasis k) : ι → ℝ) ≠ 0 :=
    fun h0 ↦ hA.eigenvectorBasis.orthonormal.ne_zero k (PiLp.ext fun i ↦ congr_fun h0 i)
  exact gershgorin_bounds_of_hasEigenvalue (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨by rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hA.mulVec_eigenvectorBasis k,
      hv⟩)
/-- `gershgorinMin A ≤ λ_min(A)`. -/
theorem gershgorinMin_le_minEigenvalue [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    gershgorinMin A ≤ hA.isSymm.minEigenvalue := by
  obtain ⟨v, hv1, heig⟩ := hA.isSymm.exists_unit_eigenvector_minEigenvalue
  exact (gershgorin_bounds_of_hasEigenvalue (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨by rwa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply],
      fun h0 ↦ by simp [h0] at hv1⟩)).1
/-- `λ_max(A) ≤ gershgorinMax A`. -/
theorem maxEigenvalue_le_gershgorinMax [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    hA.isSymm.maxEigenvalue ≤ gershgorinMax A := by
  obtain ⟨v, hv1, heig⟩ := hA.isSymm.exists_unit_eigenvector_maxEigenvalue
  exact (gershgorin_bounds_of_hasEigenvalue (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨by rwa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply],
      fun h0 ↦ by simp [h0] at hv1⟩)).2
/-- Whenever `λ_min(A) < 0`, `gershgorinMin A < 0` and `2 / |gershgorinMin A| ≤ 2 / |λ_min(A)|`. -/
theorem gershgorin_timestep_le_spectral_timestep [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hneg : hA.isSymm.minEigenvalue < 0) :
    gershgorinMin A < 0 ∧ 2 / |gershgorinMin A| ≤ 2 / |hA.isSymm.minEigenvalue| := by
  have hle := gershgorinMin_le_minEigenvalue hA
  have hg_neg : gershgorinMin A < 0 := lt_of_le_of_lt hle hneg
  refine ⟨hg_neg, ?_⟩; rw [abs_of_neg hg_neg, abs_of_neg hneg]
  exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
/-- Any nonnegative step size `Δt ≤ 2 / |gershgorinMin A|` ensures stability on
`nonposEigenspace hA`. -/
theorem forwardEuler_stable_of_gershgorin_timestep [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hneg : hA.isSymm.minEigenvalue < 0)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (hstep : Δt ≤ 2 / |gershgorinMin A|)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ nonposEigenspace hA) :
    ‖(1 + Δt • Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) v‖ ≤ ‖v‖ := by
  have hdt_le := hstep.trans (gershgorin_timestep_le_spectral_timestep hA hneg).2
  refine forwardEuler_stable_on_nonposEigenspace hA hΔt (fun k _ ↦ ?_) hv
  have hmin_le : hA.isSymm.minEigenvalue ≤ hA.eigenvalues k := by
    have hv' : (⇑(hA.eigenvectorBasis k) : ι → ℝ) ≠ 0 :=
      fun h0 ↦ hA.eigenvectorBasis.orthonormal.ne_zero k (PiLp.ext fun i ↦ congr_fun h0 i)
    exact (hA.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv' (hA.mulVec_eigenvectorBasis k)).1
  rw [abs_of_neg hneg, le_div_iff₀ (by linarith : 0 < -hA.isSymm.minEigenvalue)] at hdt_le
  nlinarith
end DecidableSpectral
end SpectralStabilityAndGershgorin

/-! ### 3. Cartesian Configuration Tridiagonal Spectrum -/

section CartesianConfiguration

/-- 1D Cartesian equilibrium Jacobian stencil `B₀ = -T_N` with `-2` on the diagonal and `1` on
the sub- and super-diagonals. -/
def cartesianBlock (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := -Matrix.poissonTridiag N
theorem cartesianBlock_def (N : ℕ) : cartesianBlock N = -Matrix.poissonTridiag N := rfl
@[simp, grind =]
theorem cartesianBlock_apply (N : ℕ) (i j : Fin N) : cartesianBlock N i j =
    if i.1 = j.1 then -2 else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := by
  rw [cartesianBlock_def, Matrix.neg_apply, Matrix.poissonTridiag_apply]; split_ifs <;> norm_num
/-- `cartesianBlock N` is symmetric. -/
theorem isSymm_cartesianBlock (N : ℕ) : (cartesianBlock N).IsSymm :=
  (Matrix.isSymm_poissonTridiag N).neg
/-- `cartesianBlock N` is Hermitian. -/
theorem isHermitian_cartesianBlock (N : ℕ) : (cartesianBlock N).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_cartesianBlock N)

/-- Exact DST-I orthogonal diagonalization of `cartesianBlock N`. -/
theorem cartesianBlock_eq_dstOneMatrix_mul_diagonal (N : ℕ) :
    cartesianBlock N = Matrix.dstOneMatrix N * Matrix.diagonal (fun j : Fin N ↦
        -2 * (1 - Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)))) *
      Matrix.dstOneMatrix N := by
  have hneg : -Matrix.diagonal (Matrix.poissonTridiagEig N) = Matrix.diagonal (fun j : Fin N ↦
      -2 * (1 - Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1)))) := by
    ext i j; by_cases h : i = j
    · subst h; simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq,
        Matrix.poissonTridiagEig_eq_two_sub_two_cos]; ring
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [cartesianBlock_def, Matrix.poissonTridiag_eq_dstOneMatrix_mul_diagonal N,
    ← Matrix.neg_mul, ← Matrix.mul_neg, hneg]

/-- Every eigenvalue `-2 (1 - cos((j + 1) π / (N + 1)))` of `cartesianBlock N` is negative. -/
theorem cartesianBlock_eig_neg (N : ℕ) (j : Fin N) :
    -2 * (1 - Real.cos (((j.1 + 1 : ℝ) * Real.pi) / ((N : ℝ) + 1))) < 0 := by
  have hpos := Matrix.poissonTridiagEig_pos N j
  rw [Matrix.poissonTridiagEig_eq_two_sub_two_cos] at hpos; linarith

/-- Leftmost eigenvalue of `gp • cartesianBlock N`: `(-2 + 2 cos(N π / (N + 1))) * gp`. -/
theorem minEigenvalue_smul_cartesianBlock (N : ℕ) [NeZero N] {gp : ℝ} (hgp : 0 ≤ gp) :
    ((isSymm_cartesianBlock N).smul gp).minEigenvalue =
      (-2 + 2 * Real.cos ((N : ℝ) * Real.pi / ((N : ℝ) + 1))) * gp := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hmin_neg : (isSymm_cartesianBlock N).minEigenvalue =
      -(Matrix.isSymm_poissonTridiag N).maxEigenvalue :=
    minEigenvalue_neg (Matrix.isSymm_poissonTridiag N)
  rw [Matrix.IsSymm.minEigenvalue_smul (isSymm_cartesianBlock N) hgp, hmin_neg,
    Matrix.maxEigenvalue_poissonTridiag N]
  have hcos : 4 * Real.cos (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 =
      2 - 2 * Real.cos ((N : ℝ) * Real.pi / ((N : ℝ) + 1)) := by
    have hne : (N : ℝ) + 1 ≠ 0 := by positivity
    have htrig : Real.cos ((N : ℝ) * Real.pi / ((N : ℝ) + 1)) =
        -Real.cos (Real.pi / ((N : ℝ) + 1)) := by
      have harg : (N : ℝ) * Real.pi / ((N : ℝ) + 1) = Real.pi - Real.pi / ((N : ℝ) + 1) := by
        field_simp; ring
      rw [harg, Real.cos_pi_sub]
    have hdbl : Real.pi / ((N : ℝ) + 1) = 2 * (Real.pi / (2 * ((N : ℝ) + 1))) := by field_simp
    rw [htrig, hdbl, Real.cos_two_mul]; ring
  rw [hcos]; ring

/-- Rightmost eigenvalue of `gp • cartesianBlock N`: `-2 (1 - cos(π / (N + 1))) * gp`. -/
theorem maxEigenvalue_smul_cartesianBlock (N : ℕ) [NeZero N] {gp : ℝ} (hgp : 0 ≤ gp) :
    ((isSymm_cartesianBlock N).smul gp).maxEigenvalue =
      -2 * (1 - Real.cos (Real.pi / ((N : ℝ) + 1))) * gp := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hmax_neg : (isSymm_cartesianBlock N).maxEigenvalue =
      -(Matrix.isSymm_poissonTridiag N).minEigenvalue :=
    maxEigenvalue_neg (Matrix.isSymm_poissonTridiag N)
  rw [Matrix.IsSymm.maxEigenvalue_smul (isSymm_cartesianBlock N) hgp, hmax_neg,
    Matrix.minEigenvalue_poissonTridiag N]
  have hsin : 4 * Real.sin (Real.pi / (2 * ((N : ℝ) + 1))) ^ 2 =
      2 - 2 * Real.cos (Real.pi / ((N : ℝ) + 1)) := by
    simpa [Matrix.poissonTridiagEig_def] using
      Matrix.poissonTridiagEig_eq_two_sub_two_cos N ⟨0, NeZero.pos N⟩
  rw [hsin]; ring

private lemma offDiagRowSum_smul_cartesianBlock_le (N : ℕ) {gp : ℝ} (hgp : 0 ≤ gp) (k : Fin N) :
    (gp • cartesianBlock N).offDiagRowSum k ≤ 2 * gp := by
  rw [Matrix.offDiagRowSum_def]
  have hterm : ∀ m ∈ Finset.univ.erase k, ‖(gp • cartesianBlock N) k m‖ =
      if k.1 + 1 = m.1 ∨ m.1 + 1 = k.1 then gp else 0 := fun m hm ↦ by
    have hne : k.1 ≠ m.1 := fun h ↦ (Finset.mem_erase.mp hm).1 (Fin.ext h.symm)
    simp only [Real.norm_eq_abs, Matrix.smul_apply, smul_eq_mul, cartesianBlock_apply, hne,
      ↓reduceIte]
    split_ifs <;> simp [abs_of_nonneg hgp]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  let s₁ := Finset.filter (fun m : Fin N ↦ k.1 + 1 = m.1) Finset.univ
  let s₂ := Finset.filter (fun m : Fin N ↦ m.1 + 1 = k.1) Finset.univ
  have hsub : Finset.filter (fun m : Fin N ↦ k.1 + 1 = m.1 ∨ m.1 + 1 = k.1)
      (Finset.univ.erase k) ⊆ s₁ ∪ s₂ := fun m hm ↦ by
    rw [Finset.mem_filter] at hm; rw [Finset.mem_union]
    rcases hm.2 with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ m, h2⟩)
  have hc1 : s₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  have hc2 : s₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    Fin.ext (by have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega)
  have hcard : ((Finset.filter (fun m : Fin N ↦ k.1 + 1 = m.1 ∨ m.1 + 1 = k.1)
      (Finset.univ.erase k)).card : ℝ) ≤ 2 := by
    exact_mod_cast (Finset.card_le_card hsub).trans ((Finset.card_union_le s₁ s₂).trans (by omega))
  nlinarith

/-- Uniform Gershgorin lower bound `-4 * gp ≤ gershgorinMin (gp • cartesianBlock N)` for `N ≥ 1`. -/
theorem neg_four_mul_le_gershgorinMin_cartesianBlock (N : ℕ) [NeZero N] {gp : ℝ} (hgp : 0 ≤ gp) :
    -4 * gp ≤ gershgorinMin (gp • cartesianBlock N) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  rw [gershgorinMin_def, Finset.le_inf'_iff]; intro k _
  have hdiag : (gp • cartesianBlock N) k k = -2 * gp := by
    simp only [Matrix.smul_apply, smul_eq_mul, cartesianBlock_apply, ↓reduceIte]; ring
  linarith [offDiagRowSum_smul_cartesianBlock_le N hgp k]

/-- Exact Gershgorin lower bound `gershgorinMin (gp • cartesianBlock N) = -4 * gp` for `N ≥ 3`. -/
theorem gershgorinMin_smul_cartesianBlock_eq (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    {gp : ℝ} (hgp : 0 ≤ gp) :
    gershgorinMin (gp • cartesianBlock N) = -4 * gp := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  refine le_antisymm ?_ (neg_four_mul_le_gershgorinMin_cartesianBlock N hgp)
  let k₁ : Fin N := ⟨1, by omega⟩; let m₀ : Fin N := ⟨0, by omega⟩; let m₂ : Fin N := ⟨2, by omega⟩
  have hle := Finset.inf'_le (f := fun k ↦ (gp • cartesianBlock N) k k -
    (gp • cartesianBlock N).offDiagRowSum k) (Finset.mem_univ k₁)
  have hdiag : (gp • cartesianBlock N) k₁ k₁ = -2 * gp := by
    simp only [Matrix.smul_apply, smul_eq_mul, cartesianBlock_apply, ↓reduceIte]; ring
  have hoff : (gp • cartesianBlock N).offDiagRowSum k₁ = 2 * gp := by
    rw [Matrix.offDiagRowSum_def]
    have hm₀ : m₀ ∈ Finset.univ.erase k₁ := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congr_arg Fin.val h; simp [m₀, k₁] at this, Finset.mem_univ _⟩
    have hm₂ : m₂ ∈ (Finset.univ.erase k₁).erase m₀ := Finset.mem_erase.mpr
      ⟨fun h ↦ by have := congr_arg Fin.val h; simp [m₂, m₀] at this, Finset.mem_erase.mpr
        ⟨fun h ↦ by have := congr_arg Fin.val h; simp [m₂, k₁] at this, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ _ hm₀, ← Finset.add_sum_erase _ _ hm₂]
    have hrest : ∑ m ∈ ((Finset.univ.erase k₁).erase m₀).erase m₂,
        ‖(gp • cartesianBlock N) k₁ m‖ = 0 := Finset.sum_eq_zero fun m hm ↦ by
      have hne2 : m ≠ m₂ := (Finset.mem_erase.mp hm).1
      have hne0 : m ≠ m₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
      have hne1 : m ≠ k₁ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).2).1
      have hv1 : k₁.1 ≠ m.1 := fun h ↦ hne1 (Fin.ext h.symm)
      have hv2 : ¬(k₁.1 + 1 = m.1 ∨ m.1 + 1 = k₁.1) := by
        rintro (h | h)
        · exact hne2 (Fin.ext (by simp [m₂, k₁] at h ⊢; omega))
        · exact hne0 (Fin.ext (by simp [m₀, k₁] at h ⊢; omega))
      simp [Matrix.smul_apply, cartesianBlock_apply, hv1, hv2]
    have h0 : ‖(gp • cartesianBlock N) k₁ m₀‖ = gp := by
      simp [Real.norm_eq_abs, Matrix.smul_apply, cartesianBlock_apply, k₁, m₀, abs_of_nonneg hgp]
    have h2 : ‖(gp • cartesianBlock N) k₁ m₂‖ = gp := by
      simp [Real.norm_eq_abs, Matrix.smul_apply, cartesianBlock_apply, k₁, m₂, abs_of_nonneg hgp]
    rw [hrest, h0, h2]; ring
  change gershgorinMin (gp • cartesianBlock N) ≤ _ at hle; linarith

/-- Cartesian stability step-size bound `1 / (2 * gp) ≤ 2 / |λ_min|`, equal to
`2 / |gershgorinMin|` when `N ≥ 3`. -/
theorem cartesianBlock_stability_timestep (N : ℕ) [NeZero N] {gp : ℝ} (hgp : 0 < gp) :
    1 / (2 * gp) ≤ 2 / |((isSymm_cartesianBlock N).smul gp).minEigenvalue| ∧
      (3 ≤ N → 2 / |gershgorinMin (gp • cartesianBlock N)| = 1 / (2 * gp)) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (NeZero.pos N)
  have hmin_neg : ((isSymm_cartesianBlock N).smul gp).minEigenvalue < 0 := by
    rw [minEigenvalue_smul_cartesianBlock N hgp.le]
    have harg_pos : 0 < (N : ℝ) * Real.pi / ((N : ℝ) + 1) := by
      have : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); positivity
    have harg_lt : (N : ℝ) * Real.pi / ((N : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
    have hcos_lt : Real.cos ((N : ℝ) * Real.pi / ((N : ℝ) + 1)) < 1 := by
      have hsin_pos := Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
      have hsq := Real.sin_sq_add_cos_sq ((N : ℝ) * Real.pi / ((N : ℝ) + 1))
      nlinarith [sq_pos_of_pos hsin_pos]
    nlinarith
  have hHerm : (gp • cartesianBlock N).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((isSymm_cartesianBlock N).smul gp)
  have hle_min : -4 * gp ≤ ((isSymm_cartesianBlock N).smul gp).minEigenvalue :=
    (neg_four_mul_le_gershgorinMin_cartesianBlock N hgp.le).trans
      (gershgorinMin_le_minEigenvalue hHerm)
  have hstep1 : 1 / (2 * gp) ≤ 2 / |((isSymm_cartesianBlock N).smul gp).minEigenvalue| := by
    rw [abs_of_neg hmin_neg, show 1 / (2 * gp) = 2 / (4 * gp) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  refine ⟨hstep1, fun hN ↦ ?_⟩
  rw [gershgorinMin_smul_cartesianBlock_eq N hN hgp.le, abs_of_neg (by linarith)]; field_simp; ring

end CartesianConfiguration

/-! ### 4. Proliferation Matrix, Weyl Perturbation, and Exact 2D/3D Eigenpairs -/

section ProliferationSpectrum

/-- **Weyl eigenvalue perturbation** for `A = A₀ + A_p`. -/
theorem weyl_eigenvalue_perturbation {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A₀ Aₚ : Matrix ι ι ℝ} (hA₀ : A₀.IsHermitian) (hAp : Aₚ.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hAp.eigenvalues₀ k + hA₀.isSymm.minEigenvalue ≤ (hA₀.add hAp).eigenvalues₀ k ∧
      (hA₀.add hAp).eigenvalues₀ k ≤ hAp.eigenvalues₀ k + hA₀.isSymm.maxEigenvalue := by
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hlo := hA₀.le_eigenvalues₀_add hAp
    (i := ⟨Fintype.card ι - 1, Nat.sub_lt hcard_pos one_pos⟩) (j := k) (k := k)
    (by change (k : ℕ) + Fintype.card ι ≤ (Fintype.card ι - 1) + (k : ℕ) + 1; omega)
  have hhi := hA₀.eigenvalues₀_add_le hAp (i := ⟨0, hcard_pos⟩) (j := k) (k := k) (by simp)
  rw [← minEigenvalue_eq_eigenvalues₀_last hA₀] at hlo
  rw [← maxEigenvalue_eq_eigenvalues₀_zero hA₀] at hhi
  exact ⟨by linarith, by linarith⟩

/-- Concatenation of two `d`-vectors into a `Fin 2 × Fin d` block vector. -/
def pairVec {d : ℕ} (u v : Fin d → ℝ) : Fin 2 × Fin d → ℝ :=
  fun p ↦ if p.1 = 0 then u p.2 else v p.2
theorem pairVec_def {d : ℕ} (u v : Fin d → ℝ) :
    pairVec u v = fun p ↦ if p.1 = 0 then u p.2 else v p.2 := rfl
@[simp, grind =] theorem pairVec_zero {d : ℕ} (u v : Fin d → ℝ) (l : Fin d) :
    pairVec u v (0, l) = u l := rfl
@[simp, grind =] theorem pairVec_one {d : ℕ} (u v : Fin d → ℝ) (l : Fin d) :
    pairVec u v (1, l) = v l := rfl
theorem dotProduct_pairVec {d : ℕ} (u₁ v₁ u₂ v₂ : Fin d → ℝ) :
    dotProduct (pairVec u₁ v₁) (pairVec u₂ v₂) = dotProduct u₁ u₂ + dotProduct v₁ v₂ := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
/-- The `2d × 2d` proliferation Jacobian block `((-A^{ij}, A^{ij}), (A^{ij}, -A^{ij}))`. -/
def prolifBlock {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := Matrix.of fun p q ↦
  if p.1 = q.1 then -subJacobian n gp g_div_r p.2 q.2 else subJacobian n gp g_div_r p.2 q.2
theorem prolifBlock_def {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    prolifBlock n gp g_div_r = Matrix.of fun p q ↦ if p.1 = q.1 then
      -subJacobian n gp g_div_r p.2 q.2 else subJacobian n gp g_div_r p.2 q.2 := rfl
@[simp, grind =]
theorem prolifBlock_apply {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) (p q : Fin 2 × Fin d) :
    prolifBlock n gp g_div_r p q = if p.1 = q.1 then -subJacobian n gp g_div_r p.2 q.2
      else subJacobian n gp g_div_r p.2 q.2 := rfl
/-- `prolifBlock n gp g_div_r` is symmetric. -/
theorem isSymm_prolifBlock {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    (prolifBlock n gp g_div_r).IsSymm := by
  refine Matrix.IsSymm.ext fun p q ↦ ?_; simp only [prolifBlock_apply, eq_comm (a := q.1)]
  split_ifs
  · exact congrArg Neg.neg ((isSymm_subJacobian n gp g_div_r).apply p.2 q.2)
  · exact (isSymm_subJacobian n gp g_div_r).apply p.2 q.2
/-- `prolifBlock n gp g_div_r` is Hermitian. -/
theorem isHermitian_prolifBlock {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    (prolifBlock n gp g_div_r).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_prolifBlock n gp g_div_r)

/-- Block action `((-A, A), (A, -A)) (u, v) = (A (v - u), A (u - v))`. -/
theorem prolifBlock_mulVec_pairVec {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) (u v : Fin d → ℝ) :
    prolifBlock n gp g_div_r *ᵥ pairVec u v =
      pairVec (subJacobian n gp g_div_r *ᵥ (v - u)) (subJacobian n gp g_div_r *ᵥ (u - v)) := by
  ext ⟨i, k⟩; fin_cases i
  · change (prolifBlock n gp g_div_r *ᵥ pairVec u v) (0, k) =
      (subJacobian n gp g_div_r *ᵥ (v - u)) k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      prolifBlock_apply, pairVec_zero, pairVec_one, Fin.isValue, ↓reduceIte, zero_ne_one,
      Pi.sub_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]; ring
  · change (prolifBlock n gp g_div_r *ᵥ pairVec u v) (1, k) =
      (subJacobian n gp g_div_r *ᵥ (u - v)) k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      prolifBlock_apply, pairVec_zero, pairVec_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      Pi.sub_apply, neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]; ring

/-- Symmetric pair `(u, u)` is a `0`-eigenvector of `prolifBlock`. -/
theorem prolifBlock_mulVec_pairVec_same {d : ℕ} (n : Fin d → ℝ) (gp g_div_r : ℝ) (u : Fin d → ℝ) :
    prolifBlock n gp g_div_r *ᵥ pairVec u u = 0 := by
  rw [prolifBlock_mulVec_pairVec, sub_self, Matrix.mulVec_zero]
  ext ⟨i, l⟩; fin_cases i <;> rfl

/-- Antisymmetric parallel pair `(n, -n)` has eigenvalue `-2 * gp`. -/
theorem prolifBlock_mulVec_pairVec_neg_self {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    (gp g_div_r : ℝ) :
    prolifBlock n gp g_div_r *ᵥ pairVec n (-n) = (-2 * gp) • pairVec n (-n) := by
  rw [prolifBlock_mulVec_pairVec, show -n - n = (-2 : ℝ) • n by ext l; simp; ring,
    show n - -n = (2 : ℝ) • n by ext l; simp; ring,
    Matrix.mulVec_smul, Matrix.mulVec_smul, subJacobian_mulVec_self hn]
  ext ⟨i, l⟩; fin_cases i <;> simp [pairVec] <;> ring

/-- Antisymmetric orthogonal pair `(m, -m)` has eigenvalue `-2 * g_div_r`. -/
theorem prolifBlock_mulVec_pairVec_neg_orth {d : ℕ} {n m : Fin d → ℝ} (hm : dotProduct n m = 0)
    (gp g_div_r : ℝ) :
    prolifBlock n gp g_div_r *ᵥ pairVec m (-m) = (-2 * g_div_r) • pairVec m (-m) := by
  rw [prolifBlock_mulVec_pairVec, show -m - m = (-2 : ℝ) • m by ext l; simp; ring,
    show m - -m = (2 : ℝ) • m by ext l; simp; ring,
    Matrix.mulVec_smul, Matrix.mulVec_smul, subJacobian_mulVec_of_dotProduct_eq_zero hm]
  ext ⟨i, l⟩; fin_cases i <;> simp [pairVec] <;> ring

/-- Proliferation Jacobian-force product. -/
theorem prolifBlock_mulVec_force {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    (gp g_div_r gr : ℝ) :
    prolifBlock n gp g_div_r *ᵥ pairVec (gr • n) (-(gr • n)) =
      pairVec ((-2 * gp * gr) • n) ((2 * gp * gr) • n) := by
  have hpair : pairVec (gr • n) (-(gr • n)) = gr • pairVec n (-n) := by
    ext ⟨i, l⟩; fin_cases i <;> simp [pairVec]
  rw [hpair, Matrix.mulVec_smul, prolifBlock_mulVec_pairVec_neg_self hn]
  ext ⟨i, l⟩; fin_cases i
  · change gr * ((-2 * gp) * n l) = (-2 * gp * gr) * n l; ring
  · change gr * ((-2 * gp) * (-n l)) = (2 * gp * gr) * n l; ring

private lemma charpoly_of_orthonormal_eigenbasis {ι κ : Type}
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (b : OrthonormalBasis κ ℝ (EuclideanSpace ℝ ι))
    {μ : κ → ℝ} (heig : ∀ k : κ, A.toEuclideanLin (b k) = μ k • b k) :
    A.charpoly = ∏ k : κ, (Polynomial.X - Polynomial.C (μ k)) := by
  have hcard : Fintype.card κ = Fintype.card ι := by
    simpa only [finrank_euclideanSpace] using (Module.finrank_eq_card_basis b.toBasis).symm
  let e : κ ≃ ι := Fintype.equivOfCardEq hcard; let b' := b.reindex e
  let U : Matrix ι ι ℝ := (EuclideanSpace.basisFun ι ℝ).toBasis.toMatrix b'.toBasis
  have hU_mem := (EuclideanSpace.basisFun ι ℝ).toMatrix_orthonormalBasis_mem_unitary b'
  have hU_mul : star U * U = 1 := hU_mem.1; have hU_mul' : U * star U = 1 := hU_mem.2
  have hAU : A * U = U * Matrix.diagonal (fun i ↦ μ (e.symm i)) := by
    apply Matrix.toEuclideanLin.injective
    refine (EuclideanSpace.basisFun ι ℝ).toBasis.ext fun i ↦ ?_
    have hUi : U *ᵥ Pi.single i 1 = ⇑(b' i) := by rw [Matrix.mulVec_single_one]; rfl
    have hmul1 : (A * U).toEuclideanLin (EuclideanSpace.basisFun ι ℝ i) =
        WithLp.toLp 2 (A *ᵥ ⇑(b' i)) := by
      simp only [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
        ← Matrix.mulVec_mulVec, hUi]
    have hmul2 : (U * Matrix.diagonal (fun j ↦ μ (e.symm j))).toEuclideanLin
        (EuclideanSpace.basisFun ι ℝ i) = μ (e.symm i) • b' i := by
      simp only [Matrix.toLpLin_apply, EuclideanSpace.basisFun_apply, PiLp.ofLp_single,
        ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one]
      have hsing : Pi.single i (μ (e.symm i)) = μ (e.symm i) • Pi.single i (1 : ℝ) := by
        ext j; by_cases h : j = i <;> simp [h]
      rw [hsing, Matrix.mulVec_smul, hUi, WithLp.toLp_smul, WithLp.toLp_ofLp]
    rw [OrthonormalBasis.coe_toBasis, hmul1, hmul2]
    simpa only [Matrix.toLpLin_apply, b', OrthonormalBasis.reindex_apply] using heig (e.symm i)
  have hA_eq : A = U * Matrix.diagonal (fun i ↦ μ (e.symm i)) * star U := by
    calc A = A * (U * star U) := by rw [hU_mul', Matrix.mul_one]
      _ = (A * U) * star U := by rw [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i ↦ μ (e.symm i)) * star U := by rw [hAU]
  have hchar : A.charpoly = (Matrix.diagonal (fun i ↦ μ (e.symm i))).charpoly := by
    rw [hA_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  rw [hchar, Matrix.charpoly_diagonal]; exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

private lemma inner_scaled_pairVec {d : ℕ} (a b c e : Fin d → ℝ) :
    ⟪(1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec a b),
      (1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec c e)⟫ =
      (1 / 2) * (dotProduct a c + dotProduct b e) := by
  have hs2 : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2) = 1 / 2 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]; linarith
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_toLp_toLp, star_trivial,
    dotProduct_comm, dotProduct_pairVec, ← mul_assoc, hs2]

private lemma prolif_mode_orthonormal {d k : ℕ} (u : Fin k → Fin d → ℝ)
    (hu : ∀ i j : Fin k, dotProduct (u i) (u j) = if i = j then 1 else 0) :
    Orthonormal ℝ fun p : Fin k × Fin 2 ↦ (1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2
      (pairVec (u p.1) (if p.2 = 0 then u p.1 else -u p.1)) := by
  have h0 : ((⟨0, by decide⟩ : Fin 2) = 0) := rfl
  have h1 : ((⟨1, by decide⟩ : Fin 2) ≠ 0) := by decide
  refine ⟨fun ⟨i, a⟩ ↦ ?_, fun ⟨i, a⟩ ⟨j, b⟩ hab ↦ ?_⟩
  · have hsq : ‖(1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2
        (pairVec (u i) (if a = 0 then u i else -u i))‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]; fin_cases a
      · simp only [Fin.isValue, h0, ↓reduceIte]
        rw [inner_scaled_pairVec, hu i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num
      · simp only [Fin.isValue, h1, ↓reduceIte]
        rw [inner_scaled_pairVec, dotProduct_neg, neg_dotProduct, neg_neg, hu i i,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num
    rcases sq_eq_one_iff.mp hsq with h | h <;> linarith [norm_nonneg
      ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec (u i) (if a = 0 then u i else -u i)))]
  · by_cases hij : i = j
    · subst hij; have hne : a ≠ b := fun h ↦ hab (congrArg (Prod.mk i) h)
      fin_cases a <;> fin_cases b
      · exact absurd rfl hne
      · simp only [Fin.isValue, h0, h1, ↓reduceIte]; rw [inner_scaled_pairVec, dotProduct_neg,
          hu i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num
      · simp only [Fin.isValue, h0, h1, ↓reduceIte]; rw [inner_scaled_pairVec, neg_dotProduct,
          hu i i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; norm_num
      · exact absurd rfl hne
    · fin_cases a <;> fin_cases b
      · simp only [Fin.isValue, h0, ↓reduceIte]; rw [inner_scaled_pairVec, hu i j,
          ite_eq_right_iff.mpr fun h ↦ absurd h hij]; norm_num
      · simp only [Fin.isValue, h0, h1, ↓reduceIte]; rw [inner_scaled_pairVec, dotProduct_neg,
          hu i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]; norm_num
      · simp only [Fin.isValue, h0, h1, ↓reduceIte]; rw [inner_scaled_pairVec, neg_dotProduct,
          hu i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]; norm_num
      · simp only [Fin.isValue, h1, ↓reduceIte]; rw [inner_scaled_pairVec, dotProduct_neg,
          neg_dotProduct, neg_neg, hu i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij]; norm_num

private lemma prolif_lin_pair_same {d : ℕ} (n u : Fin d → ℝ) (gp g_div_r : ℝ) :
    (prolifBlock n gp g_div_r).toEuclideanLin
        ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec u u)) =
      (0 : ℝ) • ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec u u)) := by
  rw [map_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, prolifBlock_mulVec_pairVec_same]; simp

private lemma prolif_lin_pair_neg_self {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    (gp g_div_r : ℝ) :
    (prolifBlock n gp g_div_r).toEuclideanLin
        ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec n (-n))) =
      (-2 * gp) • ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec n (-n))) := by
  rw [map_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, prolifBlock_mulVec_pairVec_neg_self hn,
    WithLp.toLp_smul, smul_comm]

private lemma prolif_lin_pair_neg_orth {d : ℕ} {n m : Fin d → ℝ} (hm : dotProduct n m = 0)
    (gp g_div_r : ℝ) :
    (prolifBlock n gp g_div_r).toEuclideanLin
        ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec m (-m))) =
      (-2 * g_div_r) • ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2 (pairVec m (-m))) := by
  rw [map_smul, Matrix.toLpLin_apply, WithLp.ofLp_toLp, prolifBlock_mulVec_pairVec_neg_orth hm,
    WithLp.toLp_smul, smul_comm]

private lemma prolifBlock_spectral_of_ortho {d k : ℕ} [NeZero k] {n : Fin d → ℝ}
    {gp g_div_r : ℝ} (u : Fin k → Fin d → ℝ)
    (hu : ∀ i j : Fin k, dotProduct (u i) (u j) = if i = j then 1 else 0)
    (e : Fin (k * 2) ≃ Fin k × Fin 2)
    (hcard : Fintype.card (Fin (k * 2)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2 × Fin d)))
    (μ : Fin (k * 2) → ℝ)
    (heig_mode : ∀ j : Fin (k * 2), (prolifBlock n gp g_div_r).toEuclideanLin
        ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2
          (pairVec (u (e j).1) (if (e j).2 = 0 then u (e j).1 else -u (e j).1))) =
      μ j • ((1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2
        (pairVec (u (e j).1) (if (e j).2 = 0 then u (e j).1 else -u (e j).1)))) :
    (∃ b : OrthonormalBasis (Fin (k * 2)) ℝ (EuclideanSpace ℝ (Fin 2 × Fin d)),
      ∀ j : Fin (k * 2), (prolifBlock n gp g_div_r).toEuclideanLin (b j) = μ j • b j) ∧
    (prolifBlock n gp g_div_r).charpoly =
      ∏ j : Fin (k * 2), (Polynomial.X - Polynomial.C (μ j)) := by
  have hortho := (prolif_mode_orthonormal u hu).comp _ e.injective
  let B := basisOfOrthonormalOfCardEqFinrank hortho hcard
  let b := B.toOrthonormalBasis (by simpa [B] using hortho)
  have heig : ∀ j, (prolifBlock n gp g_div_r).toEuclideanLin (b j) = μ j • b j := fun j ↦ by
    have hbj : b j = (1 / Real.sqrt 2 : ℝ) • WithLp.toLp 2
        (pairVec (u (e j).1) (if (e j).2 = 0 then u (e j).1 else -u (e j).1)) := by
      rw [Module.Basis.coe_toOrthonormalBasis]
      exact congr_fun (coe_basisOfOrthonormalOfCardEqFinrank hortho hcard) j
    rw [hbj]; exact heig_mode j
  exact ⟨⟨b, heig⟩, charpoly_of_orthonormal_eigenbasis b heig⟩

private lemma exists_ortho_complement_fin2 {n : Fin 2 → ℝ} (hn : dotProduct n n = 1) :
    ∃ m : Fin 2 → ℝ, dotProduct m m = 1 ∧ dotProduct n m = 0 := by
  simp only [dotProduct, Fin.sum_univ_two] at hn
  refine ⟨![-n 1, n 0], ?_, ?_⟩
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma exists_ortho_complement_fin3 {n : Fin 3 → ℝ} (hn : dotProduct n n = 1) :
    ∃ m₁ m₂ : Fin 3 → ℝ, dotProduct m₁ m₁ = 1 ∧ dotProduct m₂ m₂ = 1 ∧
      dotProduct n m₁ = 0 ∧ dotProduct n m₂ = 0 ∧ dotProduct m₁ m₂ = 0 := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at hn
    calc n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = n 0 * n 0 + n 1 * n 1 + n 2 * n 2 := by ring
      _ = 1 := hn
  by_cases h01 : n 0 ^ 2 + n 1 ^ 2 = 0
  · have hn0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have hn1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [dotProduct, Fin.sum_univ_three, hn0, hn1]
  · have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h01)
    let r : ℝ := Real.sqrt (n 0 ^ 2 + n 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr2 : r ^ 2 = n 0 ^ 2 + n 1 ^ 2 := Real.sq_sqrt hpos.le
    let m₁ : Fin 3 → ℝ := ![-n 1 / r, n 0 / r, 0]
    let m₂ : Fin 3 → ℝ :=
      ![n 1 * m₁ 2 - n 2 * m₁ 1, n 2 * m₁ 0 - n 0 * m₁ 2, n 0 * m₁ 1 - n 1 * m₁ 0]
    have hm₁ : dotProduct m₁ m₁ = 1 := by
      simp only [m₁, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero]
      have hnum : (-n 1 / r) * (-n 1 / r) + (n 0 / r) * (n 0 / r) =
          (n 0 ^ 2 + n 1 ^ 2) / r ^ 2 := by ring
      rw [hnum, ← hr2, div_self (pow_ne_zero 2 hr_ne)]
    have hnm₁ : dotProduct n m₁ = 0 := by
      simp only [m₁, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hm₁_sq : m₁ 0 ^ 2 + m₁ 1 ^ 2 + m₁ 2 ^ 2 = 1 := by
      simp only [dotProduct, Fin.sum_univ_three] at hm₁
      calc m₁ 0 ^ 2 + m₁ 1 ^ 2 + m₁ 2 ^ 2 =
          m₁ 0 * m₁ 0 + m₁ 1 * m₁ 1 + m₁ 2 * m₁ 2 := by ring
        _ = 1 := hm₁
    have hnm₁' : n 0 * m₁ 0 + n 1 * m₁ 1 + n 2 * m₁ 2 = 0 := by
      simpa only [dotProduct, Fin.sum_univ_three] using hnm₁
    have hlagrange : dotProduct m₂ m₂ =
        (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * (m₁ 0 ^ 2 + m₁ 1 ^ 2 + m₁ 2 ^ 2) -
          (n 0 * m₁ 0 + n 1 * m₁ 1 + n 2 * m₁ 2) ^ 2 := by
      simp only [m₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hm₂ : dotProduct m₂ m₂ = 1 := by
      rw [hlagrange, hn_sq, hm₁_sq, hnm₁']; norm_num
    have hnm₂ : dotProduct n m₂ = 0 := by
      simp only [m₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    have hm₁₂ : dotProduct m₁ m₂ = 0 := by
      simp only [m₂, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      ring
    exact ⟨m₁, m₂, hm₁, hm₂, hnm₁, hnm₂, hm₁₂⟩

/-- **Complete 3D spectral decomposition of the proliferation block**. -/
theorem prolifBlock_spectral_3D {n m₁ m₂ : Fin 3 → ℝ}
    (hn : dotProduct n n = 1) (hm₁ : dotProduct m₁ m₁ = 1) (hm₂ : dotProduct m₂ m₂ = 1)
    (hnm₁ : dotProduct n m₁ = 0) (hnm₂ : dotProduct n m₂ = 0) (hm₁₂ : dotProduct m₁ m₂ = 0)
    (gp g_div_r : ℝ) :
    let μ : Fin 6 → ℝ := ![0, -2 * gp, 0, -2 * g_div_r, 0, -2 * g_div_r]
    prolifBlock n gp g_div_r *ᵥ pairVec n n = (0 : ℝ) • pairVec n n ∧
    prolifBlock n gp g_div_r *ᵥ pairVec n (-n) = (-2 * gp) • pairVec n (-n) ∧
    prolifBlock n gp g_div_r *ᵥ pairVec m₁ m₁ = (0 : ℝ) • pairVec m₁ m₁ ∧
    prolifBlock n gp g_div_r *ᵥ pairVec m₁ (-m₁) = (-2 * g_div_r) • pairVec m₁ (-m₁) ∧
    prolifBlock n gp g_div_r *ᵥ pairVec m₂ m₂ = (0 : ℝ) • pairVec m₂ m₂ ∧
    prolifBlock n gp g_div_r *ᵥ pairVec m₂ (-m₂) = (-2 * g_div_r) • pairVec m₂ (-m₂) ∧
    (∃ b : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 2 × Fin 3)),
      ∀ k : Fin 6, (prolifBlock n gp g_div_r).toEuclideanLin (b k) = μ k • b k) ∧
    (prolifBlock n gp g_div_r).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X - Polynomial.C (-2 * gp)) *
        (Polynomial.X - Polynomial.C (-2 * g_div_r)) ^ 2 := by
  intro μ; let u : Fin 3 → Fin 3 → ℝ := ![n, m₁, m₂]
  have hu : ∀ i j : Fin 3, dotProduct (u i) (u j) = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [u, hn, hm₁, hm₂, hnm₁, hnm₂, hm₁₂, dotProduct_comm]
  let e : Fin 6 ≃ Fin 3 × Fin 2 :=
    { toFun := fun k ↦ (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
      invFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      left_inv := fun k ↦ Fin.ext (by change 2 * (k.1 / 2) + k.1 % 2 = k.1; omega)
      right_inv := fun ⟨i, a⟩ ↦ Prod.ext (Fin.ext (by change (2 * i.1 + a.1) / 2 = i.1; omega))
        (Fin.ext (by change (2 * i.1 + a.1) % 2 = a.1; omega)) }
  have hspec := prolifBlock_spectral_of_ortho u hu e (by simp) μ fun k ↦ by
    fin_cases k
    · exact prolif_lin_pair_same n n gp g_div_r
    · exact prolif_lin_pair_neg_self hn gp g_div_r
    · exact prolif_lin_pair_same n m₁ gp g_div_r
    · exact prolif_lin_pair_neg_orth hnm₁ gp g_div_r
    · exact prolif_lin_pair_same n m₂ gp g_div_r
    · exact prolif_lin_pair_neg_orth hnm₂ gp g_div_r
  refine ⟨by rw [prolifBlock_mulVec_pairVec_same, zero_smul],
    prolifBlock_mulVec_pairVec_neg_self hn gp g_div_r,
    by rw [prolifBlock_mulVec_pairVec_same, zero_smul],
    prolifBlock_mulVec_pairVec_neg_orth hnm₁ gp g_div_r,
    by rw [prolifBlock_mulVec_pairVec_same, zero_smul],
    prolifBlock_mulVec_pairVec_neg_orth hnm₂ gp g_div_r, hspec.1, ?_⟩
  rw [hspec.2, Fin.prod_univ_six]
  simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.C_0,
    sub_zero]; ring

/-- **Complete 2D spectral decomposition of the proliferation block**. -/
theorem prolifBlock_spectral_2D {n m : Fin 2 → ℝ}
    (hn : dotProduct n n = 1) (hm : dotProduct m m = 1) (hnm : dotProduct n m = 0)
    (gp g_div_r : ℝ) :
    let μ : Fin 4 → ℝ := ![0, -2 * gp, 0, -2 * g_div_r]
    prolifBlock n gp g_div_r *ᵥ pairVec n n = (0 : ℝ) • pairVec n n ∧
    prolifBlock n gp g_div_r *ᵥ pairVec n (-n) = (-2 * gp) • pairVec n (-n) ∧
    prolifBlock n gp g_div_r *ᵥ pairVec m m = (0 : ℝ) • pairVec m m ∧
    prolifBlock n gp g_div_r *ᵥ pairVec m (-m) = (-2 * g_div_r) • pairVec m (-m) ∧
    (∃ b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 2 × Fin 2)),
      ∀ k : Fin 4, (prolifBlock n gp g_div_r).toEuclideanLin (b k) = μ k • b k) ∧
    (prolifBlock n gp g_div_r).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (-2 * gp)) *
        (Polynomial.X - Polynomial.C (-2 * g_div_r)) := by
  intro μ; let u : Fin 2 → Fin 2 → ℝ := ![n, m]
  have hu : ∀ i j : Fin 2, dotProduct (u i) (u j) = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [u, hn, hm, hnm, dotProduct_comm]
  let e : Fin 4 ≃ Fin 2 × Fin 2 :=
    { toFun := fun k ↦ (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
      invFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      left_inv := fun k ↦ Fin.ext (by change 2 * (k.1 / 2) + k.1 % 2 = k.1; omega)
      right_inv := fun ⟨i, a⟩ ↦ Prod.ext (Fin.ext (by change (2 * i.1 + a.1) / 2 = i.1; omega))
        (Fin.ext (by change (2 * i.1 + a.1) % 2 = a.1; omega)) }
  have hspec := prolifBlock_spectral_of_ortho u hu e (by simp) μ fun k ↦ by
    fin_cases k
    · exact prolif_lin_pair_same n n gp g_div_r
    · exact prolif_lin_pair_neg_self hn gp g_div_r
    · exact prolif_lin_pair_same n m gp g_div_r
    · exact prolif_lin_pair_neg_orth hnm gp g_div_r
  refine ⟨by rw [prolifBlock_mulVec_pairVec_same, zero_smul],
    prolifBlock_mulVec_pairVec_neg_self hn gp g_div_r,
    by rw [prolifBlock_mulVec_pairVec_same, zero_smul],
    prolifBlock_mulVec_pairVec_neg_orth hnm gp g_div_r, hspec.1, ?_⟩
  rw [hspec.2, Fin.prod_univ_four]
  simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Polynomial.C_0,
    sub_zero]; ring

private lemma prolifBlock_extremal_of_root_bounds {d : ℕ} [Nonempty (Fin 2 × Fin d)]
    {n m : Fin d → ℝ} (hn : dotProduct n n = 1) (hm : dotProduct m m = 1)
    (hnm : dotProduct n m = 0) {gp g_div_r : ℝ}
    (hroot : ∀ r : ℝ, (prolifBlock n gp g_div_r).charpoly.IsRoot r →
      -2 * gp ≤ r ∧ r ≤ -2 * g_div_r) :
    (isSymm_prolifBlock n gp g_div_r).minEigenvalue = -2 * gp ∧
      (isSymm_prolifBlock n gp g_div_r).maxEigenvalue = -2 * g_div_r := by
  have hsym := isSymm_prolifBlock n gp g_div_r
  have hchar_root : ∀ μ v, v ≠ 0 → prolifBlock n gp g_div_r *ᵥ v = μ • v →
      (prolifBlock n gp g_div_r).charpoly.IsRoot μ := fun μ v hv heig ↦ by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by rwa [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply], hv⟩
  obtain ⟨v₁, hv₁, heig₁⟩ := hsym.exists_unit_eigenvector_minEigenvalue
  obtain ⟨v₂, hv₂, heig₂⟩ := hsym.exists_unit_eigenvector_maxEigenvalue
  have hv_n : pairVec n (-n) ≠ 0 := fun h0 ↦ by
    have h1 : dotProduct (pairVec n (-n)) (pairVec n (-n)) = 0 := by simp [h0]
    rw [dotProduct_pairVec, neg_dotProduct, dotProduct_neg, neg_neg, hn] at h1; norm_num at h1
  have hv_m : pairVec m (-m) ≠ 0 := fun h0 ↦ by
    have h1 : dotProduct (pairVec m (-m)) (pairVec m (-m)) = 0 := by simp [h0]
    rw [dotProduct_pairVec, neg_dotProduct, dotProduct_neg, neg_neg, hm] at h1; norm_num at h1
  refine ⟨le_antisymm ?_ (hroot _ (hchar_root _ v₁ (fun h ↦ by simp [h] at hv₁) heig₁)).1,
    le_antisymm (hroot _ (hchar_root _ v₂ (fun h ↦ by simp [h] at hv₂) heig₂)).2 ?_⟩
  · exact (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_n
      (prolifBlock_mulVec_pairVec_neg_self hn gp g_div_r)).1
  · exact (hsym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_m
      (prolifBlock_mulVec_pairVec_neg_orth hnm gp g_div_r)).2

/-- Extremal eigenvalues of the 3D proliferation block in the repulsive regime (`gp > 0`,
`g_div_r ≤ 0`). -/
theorem prolifBlock_extremal_eigenvalues_3D {n : Fin 3 → ℝ} (hn : dotProduct n n = 1)
    {gp g_div_r : ℝ} (hgp : 0 < gp) (hgr : g_div_r ≤ 0) :
    (isSymm_prolifBlock n gp g_div_r).minEigenvalue = -2 * gp ∧
      (isSymm_prolifBlock n gp g_div_r).maxEigenvalue = -2 * g_div_r := by
  obtain ⟨m₁, m₂, hm₁, hm₂, hnm₁, hnm₂, hm₁₂⟩ := exists_ortho_complement_fin3 hn
  obtain ⟨_, _, _, _, _, _, _, hchar⟩ :=
    prolifBlock_spectral_3D hn hm₁ hm₂ hnm₁ hnm₂ hm₁₂ gp g_div_r
  refine prolifBlock_extremal_of_root_bounds hn hm₁ hnm₁ fun r hr ↦ ?_
  rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hr
  rcases mul_eq_zero.mp hr with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hr0 : r = 0 := (pow_eq_zero_iff (by norm_num : 3 ≠ 0)).mp h1
      exact ⟨by linarith, by linarith⟩
    · have hrp : r = -2 * gp := sub_eq_zero.mp h2; exact ⟨by linarith, by linarith⟩
  · have hrr : r = -2 * g_div_r :=
      sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp h3)
    exact ⟨by linarith, by linarith⟩

/-- Extremal eigenvalues of the 2D proliferation block in the repulsive regime (`gp > 0`,
`g_div_r ≤ 0`). -/
theorem prolifBlock_extremal_eigenvalues_2D {n : Fin 2 → ℝ} (hn : dotProduct n n = 1)
    {gp g_div_r : ℝ} (hgp : 0 < gp) (hgr : g_div_r ≤ 0) :
    (isSymm_prolifBlock n gp g_div_r).minEigenvalue = -2 * gp ∧
      (isSymm_prolifBlock n gp g_div_r).maxEigenvalue = -2 * g_div_r := by
  obtain ⟨m, hm, hnm⟩ := exists_ortho_complement_fin2 hn
  obtain ⟨_, _, _, _, _, hchar⟩ := prolifBlock_spectral_2D hn hm hnm gp g_div_r
  refine prolifBlock_extremal_of_root_bounds hn hm hnm fun r hr ↦ ?_
  rw [Polynomial.IsRoot.def, hchar, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hr
  rcases mul_eq_zero.mp hr with h12 | h3
  · rcases mul_eq_zero.mp h12 with h1 | h2
    · have hr0 : r = 0 := (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp h1
      exact ⟨by linarith, by linarith⟩
    · have hrp : r = -2 * gp := sub_eq_zero.mp h2; exact ⟨by linarith, by linarith⟩
  · have hrr : r = -2 * g_div_r := sub_eq_zero.mp h3
    exact ⟨by linarith, by linarith⟩

/-- Full `N`-cell proliferation matrix `A_p ∈ ℝ^{(N d) × (N d)}`. -/
def prolifMatrix {d N : ℕ} (i₁ i₂ : Fin N) (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    Matrix (Fin N × Fin d) (Fin N × Fin d) ℝ := Matrix.of fun p q ↦
  if (p.1 = i₁ ∧ q.1 = i₁) ∨ (p.1 = i₂ ∧ q.1 = i₂) then -subJacobian n gp g_div_r p.2 q.2
  else if (p.1 = i₁ ∧ q.1 = i₂) ∨ (p.1 = i₂ ∧ q.1 = i₁) then subJacobian n gp g_div_r p.2 q.2
  else 0
theorem prolifMatrix_def {d N : ℕ} (i₁ i₂ : Fin N) (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    prolifMatrix i₁ i₂ n gp g_div_r = Matrix.of fun p q ↦
      if (p.1 = i₁ ∧ q.1 = i₁) ∨ (p.1 = i₂ ∧ q.1 = i₂) then -subJacobian n gp g_div_r p.2 q.2
      else if (p.1 = i₁ ∧ q.1 = i₂) ∨ (p.1 = i₂ ∧ q.1 = i₁) then subJacobian n gp g_div_r p.2 q.2
      else 0 := rfl
@[simp, grind =]
theorem prolifMatrix_apply {d N : ℕ} (i₁ i₂ : Fin N) (n : Fin d → ℝ) (gp g_div_r : ℝ)
    (p q : Fin N × Fin d) : prolifMatrix i₁ i₂ n gp g_div_r p q =
      if (p.1 = i₁ ∧ q.1 = i₁) ∨ (p.1 = i₂ ∧ q.1 = i₂) then -subJacobian n gp g_div_r p.2 q.2
      else if (p.1 = i₁ ∧ q.1 = i₂) ∨ (p.1 = i₂ ∧ q.1 = i₁) then subJacobian n gp g_div_r p.2 q.2
      else 0 := rfl
/-- `prolifMatrix i₁ i₂ n gp g_div_r` is symmetric. -/
theorem isSymm_prolifMatrix {d N : ℕ} (i₁ i₂ : Fin N) (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    (prolifMatrix i₁ i₂ n gp g_div_r).IsSymm := by
  refine Matrix.IsSymm.ext fun p q ↦ ?_; simp only [prolifMatrix_apply]
  have h1 : ((q.1 = i₁ ∧ p.1 = i₁) ∨ (q.1 = i₂ ∧ p.1 = i₂)) ↔
      ((p.1 = i₁ ∧ q.1 = i₁) ∨ (p.1 = i₂ ∧ q.1 = i₂)) := by tauto
  have h2 : ((q.1 = i₁ ∧ p.1 = i₂) ∨ (q.1 = i₂ ∧ p.1 = i₁)) ↔
      ((p.1 = i₁ ∧ q.1 = i₂) ∨ (p.1 = i₂ ∧ q.1 = i₁)) := by tauto
  rw [if_congr h1 rfl (if_congr h2 rfl rfl)]; split_ifs
  · exact congrArg Neg.neg ((isSymm_subJacobian n gp g_div_r).apply p.2 q.2)
  · exact (isSymm_subJacobian n gp g_div_r).apply p.2 q.2
  · rfl
/-- Coordinate basis vectors on spectator cells `j ∉ {i₁, i₂}` lie in `ker (prolifMatrix)`. -/
theorem prolifMatrix_mulVec_single_eq_zero {d N : ℕ} {i₁ i₂ j : Fin N}
    (hj₁ : j ≠ i₁) (hj₂ : j ≠ i₂) (l : Fin d) (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    prolifMatrix i₁ i₂ n gp g_div_r *ᵥ Pi.single (j, l) 1 = 0 := by
  ext p; rw [Matrix.mulVec_single_one]; simp [prolifMatrix_apply, hj₁, hj₂]
/-- Embedding the proliferation block yields at least `d * (N - 2)` spectator `0`-modes. -/
theorem finrank_ker_prolifMatrix_ge {d N : ℕ} {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂)
    (n : Fin d → ℝ) (gp g_div_r : ℝ) :
    d * (N - 2) ≤ Module.finrank ℝ (LinearMap.ker (prolifMatrix i₁ i₂ n gp g_div_r).toLin') := by
  let S : Finset (Fin N) := (Finset.univ.erase i₁).erase i₂
  let f : (S × Fin d → ℝ) →ₗ[ℝ] (Fin N × Fin d → ℝ) :=
    { toFun := fun c p ↦ if hp : p.1 ∈ S then c (⟨p.1, hp⟩, p.2) else 0
      map_add' := fun c₁ c₂ ↦ by ext p; by_cases hp : p.1 ∈ S <;> simp [hp]
      map_smul' := fun r c ↦ by ext p; by_cases hp : p.1 ∈ S <;> simp [hp] }
  have hf_inj : Function.Injective f := fun c₁ c₂ hc ↦ by
    ext ⟨⟨j, hj⟩, l⟩; simpa [f, hj] using congr_fun hc (j, l)
  have hrange_le : LinearMap.range f ≤ LinearMap.ker (prolifMatrix i₁ i₂ n gp g_div_r).toLin' := by
    rintro _ ⟨c, rfl⟩; rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    ext p; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    by_cases hq : q.1 ∈ S
    · have hq₂ : q.1 ≠ i₂ := (Finset.mem_erase.mp hq).1
      have hq₁ : q.1 ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
      simp [prolifMatrix_apply, hq₁, hq₂]
    · simp [f, hq]
  have hS_card : S.card = N - 2 := by
    have hi₂ : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hi₂, Finset.card_erase_of_mem (Finset.mem_univ i₁),
      Finset.card_univ, Fintype.card_fin]; omega
  calc d * (N - 2) = S.card * d := by rw [hS_card, mul_comm]
    _ = Module.finrank ℝ (S × Fin d → ℝ) := by simp [Fintype.card_coe]
    _ = Module.finrank ℝ (LinearMap.range f) := (LinearMap.finrank_range_of_inj hf_inj).symm
    _ ≤ Module.finrank ℝ (LinearMap.ker (prolifMatrix i₁ i₂ n gp g_div_r).toLin') :=
      Submodule.finrank_mono hrange_le

/-- Max-norm `‖A_p F‖_∞ = 2 g'(r₀) |g(r₀)| ‖n‖_∞`. -/
theorem prolifBlock_force_supNorm {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    {gp : ℝ} (hgp : 0 ≤ gp) (g_div_r gr : ℝ) :
    ‖prolifBlock n gp g_div_r *ᵥ pairVec (gr • n) (-(gr • n))‖ = 2 * gp * |gr| * ‖n‖ := by
  rw [prolifBlock_mulVec_force hn]
  have hnorm_pair :
      ‖pairVec ((-2 * gp * gr) • n) ((2 * gp * gr) • n)‖ = |2 * gp * gr| * ‖n‖ := by
    have h1 : ∀ p : Fin 2 × Fin d,
        ‖pairVec ((-2 * gp * gr) • n) ((2 * gp * gr) • n) p‖ ≤ |2 * gp * gr| * ‖n‖ := by
      rintro ⟨i, l⟩
      have hnl : |n l| ≤ ‖n‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm n l
      fin_cases i
      · change |(-2 * gp * gr) * n l| ≤ |2 * gp * gr| * ‖n‖
        rw [show -2 * gp * gr = -(2 * gp * gr) by ring, abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left hnl (abs_nonneg _)
      · change |(2 * gp * gr) * n l| ≤ |2 * gp * gr| * ‖n‖
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hnl (abs_nonneg _)
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr h1) ?_
    by_cases h0 : |2 * gp * gr| = 0
    · rw [h0, zero_mul]; exact norm_nonneg _
    · have hpos : 0 < |2 * gp * gr| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      rw [← le_div_iff₀' hpos]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun l ↦ ?_
      rw [le_div_iff₀' hpos]
      have hle := norm_le_pi_norm (pairVec ((-2 * gp * gr) • n) ((2 * gp * gr) • n)) (1, l)
      simpa only [pairVec_one, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul] using hle
  rw [hnorm_pair, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hgp]

/-- **Proliferation time-step restriction**. -/
theorem prolif_timestep_bound_iff {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    {gp gr ε Δt : ℝ} (hgp : 0 < gp) (hgr : gr ≠ 0) (hε : 0 ≤ ε) (hΔt : 0 ≤ Δt)
    (g_div_r : ℝ) :
    (-2 ≤ Δt * (-2 * gp) ∧
        (1 / 2 : ℝ) * Δt ^ 2 * ‖prolifBlock n gp g_div_r *ᵥ pairVec (gr • n) (-(gr • n))‖ ≤ ε) ↔
      Δt ≤ min (1 / gp) (Real.sqrt (ε / (gp * |gr| * ‖n‖))) := by
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hn
  have hden_pos : 0 < gp * |gr| * ‖n‖ := by have : 0 < |gr| := abs_pos.mpr hgr; positivity
  rw [prolifBlock_force_supNorm hn hgp.le g_div_r gr, le_min_iff]
  constructor
  · rintro ⟨hstab, hacc⟩
    refine ⟨(le_div_iff₀ hgp).mpr (by linarith), ?_⟩
    rw [Real.le_sqrt hΔt (div_nonneg hε hden_pos.le), le_div_iff₀ hden_pos]; linarith
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ hgp] at h1
    rw [Real.le_sqrt hΔt (div_nonneg hε hden_pos.le), le_div_iff₀ hden_pos] at h2
    exact ⟨by linarith, by linarith⟩

/-- When `ε * gp / (|gr| * ‖n‖) < 1`, accuracy dominates stability after proliferation. -/
theorem prolif_timestep_accuracy_dominated {d : ℕ} {n : Fin d → ℝ} (hn : dotProduct n n = 1)
    {gp gr ε : ℝ} (hgp : 0 < gp) (hgr : gr ≠ 0) (hdom : ε * gp / (|gr| * ‖n‖) < 1) :
    min (1 / gp) (Real.sqrt (ε / (gp * |gr| * ‖n‖))) =
      Real.sqrt (ε / (gp * |gr| * ‖n‖)) := by
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hn
  have hgr_pos : 0 < |gr| := abs_pos.mpr hgr
  have hlt : Real.sqrt (ε / (gp * |gr| * ‖n‖)) < 1 / gp := by
    rw [Real.sqrt_lt' (by positivity)]; rw [div_lt_one (by positivity)] at hdom
    have hden_pos : 0 < gp * |gr| * ‖n‖ := by positivity
    rw [div_pow, one_pow, div_lt_div_iff₀ hden_pos (pow_pos hgp 2)]; nlinarith
  exact min_eq_right hlt.le

end ProliferationSpectrum

/-! ### 5. Concrete Non-Vacuity Witness -/
section Witnesses
/-- Concrete 3D proliferation witness (`r₀ = 0.3, s = 1, r_A = 1.5, μ = 5.7`). -/
theorem witness_prolif_3D_cubic :
    let r₀ : ℝ := 3 / 10; let s : ℝ := 1; let rA : ℝ := 3 / 2; let μ : ℝ := 57 / 10
    let g : ℝ → ℝ := fun r ↦ μ * (r - rA) ^ 2 * (r - s)
    let gp : ℝ := 2223 / 125; let gr : ℝ := g r₀; let n : Fin 3 → ℝ := ![3 / 5, 4 / 5, 0]
    HasDerivAt g gp r₀ ∧ 0 < gp ∧ gr < 0 ∧ -2 * gp < 0 ∧ 0 < -2 * (gr / r₀) ∧
      (isSymm_prolifBlock n gp (gr / r₀)).minEigenvalue = -2 * gp ∧
      (isSymm_prolifBlock n gp (gr / r₀)).maxEigenvalue = -2 * (gr / r₀) := by
  intro r₀ s rA μ g gp gr n
  have hderiv : HasDerivAt g gp r₀ := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r - rA) 1 r₀ := (hasDerivAt_id r₀).sub_const rA
    have h2 : HasDerivAt (fun r : ℝ ↦ μ * (r - rA) ^ 2) (μ * (2 * (r₀ - rA) ^ 1 * 1)) r₀ :=
      (HasDerivAt.pow h1 2).const_mul μ
    have h5 := h2.mul ((hasDerivAt_id r₀).sub_const s)
    have hfun : (fun r ↦ μ * (r - rA) ^ 2) * (fun r ↦ id r - s) = g := by ext r; simp [g]
    have hval : μ * (2 * (r₀ - rA) ^ 1 * 1) * (id r₀ - s) + μ * (r₀ - rA) ^ 2 * 1 = gp := by
      norm_num [r₀, s, rA, μ, gp]
    rwa [hfun, hval] at h5
  have hn : dotProduct n n = 1 := by simp [n, dotProduct, Fin.sum_univ_three]; norm_num
  have hgp_pos : 0 < gp := by norm_num [gp]
  have hgr_neg : gr < 0 := by norm_num [gr, g, r₀, s, rA, μ]
  have hgr_div_neg : gr / r₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hgr_neg.le (by norm_num [r₀])
  have hext := prolifBlock_extremal_eigenvalues_3D hn hgp_pos hgr_div_neg
  refine ⟨hderiv, hgp_pos, hgr_neg, by linarith, ?_, hext.1, hext.2⟩; norm_num [gr, g, r₀, s, rA, μ]
end Witnesses
end Papers.arxiv_2206_00339
