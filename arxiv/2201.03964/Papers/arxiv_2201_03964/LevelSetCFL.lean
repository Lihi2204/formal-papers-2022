module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenbin Li, Kangzhi Wang, Tingting Fan, "A
   stochastic gradient descent approach with partitioned-truncated singular value decomposition
   for large-scale inverse problems of magnetic modulus data", arXiv:2201.03964,
   https://arxiv.org/abs/2201.03964, DOI: https://doi.org/10.1088/1361-6420/ac6a03. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03964.VariationalSGD

/-!
# Narrow-Band Hamilton–Jacobi Viscosity Evolution, CFL Step-Size Rules, and 3D Discrete Stability

Narrow-band Dirac regularization, scalar normal-velocity reduction, Hamilton–Jacobi artificial-
viscosity evolution, Courant–Friedrichs–Lewy (CFL) step-size rules, 3D Osher–Fedkiw Godunov upwind
discretization, repaired Euclidean CFL discrete min-max stability, inviscid step-size
analysis, 1D axial specialization, shallow normal-velocity CFL witness, and CFL source
discrepancies:

1. **Tubular Dirac, normal velocity, and Hamilton–Jacobi viscosity evolution**: `tubularDirac`,
   `normalVelocity`, `miniBatchGradient_tubularDirac_eq`,
   `miniBatchGradient_eq_normalVelocity_mul_norm_gradient`, `miniBatchEvolutionRHS_eq_hjViscosity`,
   and `eulerLevelSetUpdate`.
2. **Paper CFL rules and repaired 3D Euclidean CFL condition**: `paperCflDenominator`,
   `satisfiesPaperCFL`, `cflStepSize`, `cflStepSizeInviscid`, `invSqSum`,
   `euclideanCflDenominator`, and `satisfiesEuclideanCFL`.
3. **3D stencils, Godunov upwind + 7-point Laplacian, and min-max principle**: `fwdDiffX`,
   `bwdDiffX`, `fwdDiffY`, `bwdDiffY`, `fwdDiffZ`, `bwdDiffZ`, `discreteLaplacian3D`,
   `godunovAxisSq`, `godunovUpwindNorm`, `hjGodunovStep`, `stencil3D`, `stencilMin3D`,
   `stencilMax3D`, affine consistency, and `hjGodunovStep_mem_Icc`.
4. **3D CFL counterexamples**: `unitPyramid3D`, `linearDiagonalUpwindStep`, and `checkerboard3D`,
   refuting both `hjGodunovStep` min-max stability and `linearDiagonalUpwindStep` contractivity
   under `satisfiesPaperCFL` at `dt = 3 / 5, dx = dy = dz = 1`.
5. **Inviscid step-size limitation, 1D specialization, and 3D shallow CFL witness**:
   `satisfiesPaperCFL_cflStepSizeInviscid_iff`, `not_satisfiesPaperCFL_cflStepSizeInviscid_shallow`,
   `hjGodunovStep_mem_Icc_axisX`, and `shallowNormalVelocity_cfl_witness`.

## Main declarations

* `tubularDirac`, `tubularDirac_of_abs_lt`, `tubularDirac_of_le_abs`, `tubularDirac_nonneg`,
  `tubularDirac_eq_one_of_isEikonalOn`, `tubularDirac_sphereSignedDist_eq_one`.
* `normalVelocity`, `normalVelocity_of_abs_lt`, `normalVelocity_of_le_abs`,
  `miniBatchGradient_tubularDirac_eq`, `miniBatchGradient_eq_normalVelocity_mul_norm_gradient`,
  `miniBatchEvolutionRHS_eq_hjViscosity`, `eulerLevelSetUpdate`,
  `eulerLevelSetUpdate_miniBatchEvolutionRHS_eq`.
* `paperCflDenominator`, `satisfiesPaperCFL`, `cflStepSize`, `cflStepSizeInviscid`,
  `cflStepSize_inviscid_eq`, `cflStepSize_le_cflStepSizeInviscid`, `satisfiesPaperCFL_cflStepSize`,
  `invSqSum`, `euclideanCflDenominator`, `euclideanCflDenominator_pos`, `satisfiesEuclideanCFL`,
  `paperCflDenominator_le_euclideanCflDenominator`,
  `paperCflDenominator_lt_euclideanCflDenominator`,
  `satisfiesPaperCFL_of_satisfiesEuclideanCFL_of_lt_one`,
  `satisfiesPaperCFL_of_satisfiesEuclideanCFL_of_pos`.
* `fwdDiffX`, `bwdDiffX`, `fwdDiffY`, `bwdDiffY`, `fwdDiffZ`, `bwdDiffZ`, `discreteLaplacian3D`,
  `godunovAxisSq`, `godunovUpwindNorm`, `hjGodunovStep`, `discreteLaplacian3D_affine`,
  `godunovUpwindNorm_affine`, `stencil3D`, `stencilMin3D`, `stencilMax3D`,
  `hjGodunovStep_mem_Icc`, `hjGodunovStep_mem_stencilIcc`.
* `unitPyramid3D`, `satisfiesPaperCFL_three_fifths`, `hjGodunovStep_unitPyramid3D_neg`,
  `not_hjGodunovStep_mem_Icc_of_satisfiesPaperCFL`, `linearDiagonalUpwindStep`,
  `abs_linearDiagonalUpwindStep_le`, `checkerboard3D`, `abs_checkerboard3D_le_one`,
  `one_lt_abs_linearDiagonalUpwindStep_checkerboard3D`,
  `not_linearDiagonalUpwindStep_contractive_of_satisfiesPaperCFL`.
* `satisfiesPaperCFL_cflStepSizeInviscid_iff`, `not_satisfiesPaperCFL_cflStepSizeInviscid_shallow`,
  `hjGodunovStep_mem_Icc_axisX`, `shallowNormalVelocity_cfl_witness`.

## Source correspondence

* Algorithm 1, Step 6 and forward-Euler stepping (`paper.tex`,
  lines 201, 232): `eulerLevelSetUpdate`, `eulerLevelSetUpdate_miniBatchEvolutionRHS_eq`.
* `\label{eqn23}`–`\label{eqn27}` (`paper.tex`, lines 213–231): `tubularDirac`,
  `tubularDirac_eq_one_of_isEikonalOn`, `normalVelocity`, `miniBatchGradient_tubularDirac_eq`,
  `miniBatchGradient_eq_normalVelocity_mul_norm_gradient`, `miniBatchEvolutionRHS_eq_hjViscosity`.
* `\label{eqn28}`–`\label{eqn29_1}` (`paper.tex`, lines 233–243): `paperCflDenominator`,
  `satisfiesPaperCFL`, `cflStepSize`, `cflStepSizeInviscid`, `cflStepSize_inviscid_eq`,
  `cflStepSize_le_cflStepSizeInviscid`, `satisfiesPaperCFL_cflStepSize`, `invSqSum`,
  `euclideanCflDenominator`, `satisfiesEuclideanCFL`,
  `paperCflDenominator_le_euclideanCflDenominator`, `hjGodunovStep`, `hjGodunovStep_mem_Icc`,
  `hjGodunovStep_mem_stencilIcc`, `satisfiesPaperCFL_cflStepSizeInviscid_iff`,
  `hjGodunovStep_mem_Icc_axisX`.
-/

@[expose] public section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2201_03964

/-! ### 1. Narrow-band Dirac delta, normal velocity, and Hamilton–Jacobi viscosity evolution -/

/-- Narrow-band numerical Dirac `χ_{T_ε}(r') * ‖∇φ(r')‖` on `EuclideanGeometry.openTube φ ε`. -/
noncomputable def tubularDirac (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (EuclideanGeometry.openTube φ ε).indicator (fun x ↦ ‖gradient φ x‖) r'
lemma tubularDirac_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (r' : EuclideanSpace ℝ (Fin 3)) :
    tubularDirac φ ε r' =
      (EuclideanGeometry.openTube φ ε).indicator (fun x ↦ ‖gradient φ x‖) r' := rfl

/-- When `|φ r'| < ε`, `tubularDirac φ ε r'` equals `‖gradient φ r'‖`. -/
theorem tubularDirac_of_abs_lt {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℝ}
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : |φ r'| < ε) :
    tubularDirac φ ε r' = ‖gradient φ r'‖ := by
  rw [tubularDirac_def, Set.indicator_of_mem (EuclideanGeometry.mem_openTube_iff.mpr hr')]

/-- Outside the open `ε`-tube (`ε ≤ |φ r'|`), `tubularDirac φ ε r'` vanishes. -/
theorem tubularDirac_of_le_abs {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℝ}
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : ε ≤ |φ r'|) :
    tubularDirac φ ε r' = 0 := by
  rw [tubularDirac_def,
    Set.indicator_of_notMem fun h ↦ not_lt_of_ge hr' (EuclideanGeometry.mem_openTube_iff.mp h)]

/-- `tubularDirac φ ε r'` is nonnegative for all `φ`, `ε`, and `r'`. -/
theorem tubularDirac_nonneg (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (r' : EuclideanSpace ℝ (Fin 3)) : 0 ≤ tubularDirac φ ε r' := by
  rw [tubularDirac_def]; exact Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) r'

/-- When `φ` is eikonal on `EuclideanGeometry.openTube φ ε` and `|φ r'| < ε`, `tubularDirac = 1`. -/
theorem tubularDirac_eq_one_of_isEikonalOn {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℝ}
    (heik : EuclideanGeometry.IsEikonalOn φ (EuclideanGeometry.openTube φ ε))
    {r' : EuclideanSpace ℝ (Fin 3)} (hr' : |φ r'| < ε) :
    tubularDirac φ ε r' = 1 := by
  rw [tubularDirac_of_abs_lt hr']
  exact (EuclideanGeometry.isEikonalOn_iff.mp heik).2 r'
    (EuclideanGeometry.mem_openTube_iff.mpr hr')

/-- Curved 3D sphere witness: `tubularDirac (sphereSignedDist (1 / 2)) (1 / 4) = 1` on its tube. -/
theorem tubularDirac_sphereSignedDist_eq_one {r' : EuclideanSpace ℝ (Fin 3)}
    (hr' : |EuclideanGeometry.sphereSignedDist (1 / 2) r'| < 1 / 4) :
    tubularDirac (EuclideanGeometry.sphereSignedDist (1 / 2)) (1 / 4) r' = 1 := by
  refine tubularDirac_eq_one_of_isEikonalOn
    ((EuclideanGeometry.isEikonalOn_sphereSignedDist (d := 3) (1 / 2)).mono fun x hx ↦ ?_) hr'
  have hlt := abs_lt.mp (by simpa using EuclideanGeometry.mem_openTube_iff.mp hx)
  rintro rfl; norm_num at hlt

/-- Scalar normal velocity field driving the level-set interface over mini-batch `S`, supported on
`EuclideanGeometry.openTube φ ε`. -/
noncomputable def normalVelocity {M : ℕ} (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ((B0 * κ₀) / (4 * Real.pi * (#S : ℝ))) *
    (EuclideanGeometry.openTube φ ε).indicator (fun _ ↦ 1) r' *
    ∑ s : Fin 3, ∑ i ∈ S,
      (B (sensor i) s / magneticModulus (B (sensor i))) *
        (magneticModulus (B (sensor i)) - dStar (sensor i)) * magneticKernel b0Hat (sensor i) r' s
lemma normalVelocity_def {M : ℕ} (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (r' : EuclideanSpace ℝ (Fin 3)) :
    normalVelocity B0 b0Hat κ₀ φ ε B dStar sensor S r' =
      ((B0 * κ₀) / (4 * Real.pi * (#S : ℝ))) *
        (EuclideanGeometry.openTube φ ε).indicator (fun _ ↦ 1) r' *
        ∑ s : Fin 3, ∑ i ∈ S,
          (B (sensor i) s / magneticModulus (B (sensor i))) *
            (magneticModulus (B (sensor i)) - dStar (sensor i)) *
            magneticKernel b0Hat (sensor i) r' s := rfl
@[simp, grind =] lemma normalVelocity_zero_left {M : ℕ} (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (r' : EuclideanSpace ℝ (Fin 3)) :
    normalVelocity 0 b0Hat κ₀ φ ε B dStar sensor S r' = 0 := by simp [normalVelocity_def]
@[simp, grind =] lemma normalVelocity_zero_kappa {M : ℕ} (B0 : ℝ)
    (b0Hat : EuclideanSpace ℝ (Fin 3)) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (r' : EuclideanSpace ℝ (Fin 3)) :
    normalVelocity B0 b0Hat 0 φ ε B dStar sensor S r' = 0 := by simp [normalVelocity_def]
@[simp, grind =] lemma normalVelocity_empty {M : ℕ} (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (r' : EuclideanSpace ℝ (Fin 3)) :
    normalVelocity B0 b0Hat κ₀ φ ε B dStar sensor ∅ r' = 0 := by simp [normalVelocity_def]

/-- When `|φ r'| < ε`, `normalVelocity` drops the tubular indicator factor. -/
theorem normalVelocity_of_abs_lt {M : ℕ} (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℝ}
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) {r' : EuclideanSpace ℝ (Fin 3)} (hr' : |φ r'| < ε) :
    normalVelocity B0 b0Hat κ₀ φ ε B dStar sensor S r' =
      ((B0 * κ₀) / (4 * Real.pi * (#S : ℝ))) *
        ∑ s : Fin 3, ∑ i ∈ S,
          (B (sensor i) s / magneticModulus (B (sensor i))) *
            (magneticModulus (B (sensor i)) - dStar (sensor i)) *
            magneticKernel b0Hat (sensor i) r' s := by
  rw [normalVelocity_def, Set.indicator_of_mem (EuclideanGeometry.mem_openTube_iff.mpr hr'),
    mul_one]

/-- Outside the open `ε`-tube (`ε ≤ |φ r'|`), `normalVelocity` vanishes. -/
theorem normalVelocity_of_le_abs {M : ℕ} (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {ε : ℝ}
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) {r' : EuclideanSpace ℝ (Fin 3)} (hr' : ε ≤ |φ r'|) :
    normalVelocity B0 b0Hat κ₀ φ ε B dStar sensor S r' = 0 := by
  rw [normalVelocity_def,
    Set.indicator_of_notMem fun h ↦ not_lt_of_ge hr' (EuclideanGeometry.mem_openTube_iff.mp h),
    mul_zero, zero_mul]

/-- Double-sum expansion of the mini-batch stochastic gradient with `tubularDirac φ ε`. -/
theorem miniBatchGradient_tubularDirac_eq {M : ℕ} (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (r' : EuclideanSpace ℝ (Fin 3)) :
    miniBatchGradient
        (fun i ↦ pointwiseMisfitGrad B0 b0Hat κ₀ (tubularDirac φ ε) B dStar (sensor i)) S r' =
      ((B0 * κ₀) / (4 * Real.pi * (#S : ℝ))) * tubularDirac φ ε r' *
        ∑ s : Fin 3, ∑ i ∈ S,
          (B (sensor i) s / magneticModulus (B (sensor i))) *
            (magneticModulus (B (sensor i)) - dStar (sensor i)) *
            magneticKernel b0Hat (sensor i) r' s :=
  miniBatchGradient_pointwiseMisfitGrad_apply B0 b0Hat κ₀ (tubularDirac φ ε) B dStar sensor S r'

/-- With `tubularDirac φ ε`, the mini-batch stochastic gradient equals `normalVelocity * ‖∇φ‖`. -/
theorem miniBatchGradient_eq_normalVelocity_mul_norm_gradient {M : ℕ} (B0 : ℝ)
    (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (r' : EuclideanSpace ℝ (Fin 3)) :
    miniBatchGradient
        (fun i ↦ pointwiseMisfitGrad B0 b0Hat κ₀ (tubularDirac φ ε) B dStar (sensor i)) S r' =
      normalVelocity B0 b0Hat κ₀ φ ε B dStar sensor S r' * ‖gradient φ r'‖ := by
  rw [miniBatchGradient_tubularDirac_eq, tubularDirac_def, normalVelocity_def]
  by_cases h : r' ∈ EuclideanGeometry.openTube φ ε
  · simp [h]; ring
  · simp [h]

/-- With `tubularDirac φ ε`, `miniBatchEvolutionRHS` reduces to `-V_n * ‖∇φ‖ + α * Δφ`. -/
theorem miniBatchEvolutionRHS_eq_hjViscosity {M : ℕ} (B0 : ℝ) (b0Hat : EuclideanSpace ℝ (Fin 3))
    (κ₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (α : ℝ) (r' : EuclideanSpace ℝ (Fin 3)) :
    miniBatchEvolutionRHS
        (fun i ↦ pointwiseMisfitGrad B0 b0Hat κ₀ (tubularDirac φ ε) B dStar (sensor i)) S α φ r' =
      -normalVelocity B0 b0Hat κ₀ φ ε B dStar sensor S r' * ‖gradient φ r'‖ +
        α * EuclideanGeometry.euclideanDiv (gradient φ) r' := by
  rw [miniBatchEvolutionRHS_def, miniBatchGradient_eq_normalVelocity_mul_norm_gradient]; ring

/-- Explicit forward-Euler level-set update `φ(r') + dt * rhs(r')` with time step `dt`. -/
def eulerLevelSetUpdate (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (dt : ℝ)
    (rhs : EuclideanSpace ℝ (Fin 3) → ℝ) (r' : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  φ r' + dt * rhs r'
lemma eulerLevelSetUpdate_def (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (dt : ℝ)
    (rhs : EuclideanSpace ℝ (Fin 3) → ℝ) (r' : EuclideanSpace ℝ (Fin 3)) :
    eulerLevelSetUpdate φ dt rhs r' = φ r' + dt * rhs r' := rfl
@[simp, grind =] lemma eulerLevelSetUpdate_zero_dt (φ rhs : EuclideanSpace ℝ (Fin 3) → ℝ)
    (r' : EuclideanSpace ℝ (Fin 3)) : eulerLevelSetUpdate φ 0 rhs r' = φ r' := by
  simp [eulerLevelSetUpdate_def]
@[simp, grind =] lemma eulerLevelSetUpdate_zero_rhs (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (dt : ℝ)
    (r' : EuclideanSpace ℝ (Fin 3)) : eulerLevelSetUpdate φ dt 0 r' = φ r' := by
  simp [eulerLevelSetUpdate_def]

/-- Explicit forward-Euler level-set step along `miniBatchEvolutionRHS` with `tubularDirac φ ε`. -/
theorem eulerLevelSetUpdate_miniBatchEvolutionRHS_eq {M : ℕ} (B0 : ℝ)
    (b0Hat : EuclideanSpace ℝ (Fin 3)) (κ₀ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (B : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (dStar : EuclideanSpace ℝ (Fin 3) → ℝ) (sensor : Fin M → EuclideanSpace ℝ (Fin 3))
    (S : Finset (Fin M)) (α dt : ℝ) (r' : EuclideanSpace ℝ (Fin 3)) :
    eulerLevelSetUpdate φ dt
        (miniBatchEvolutionRHS
          (fun i ↦ pointwiseMisfitGrad B0 b0Hat κ₀ (tubularDirac φ ε) B dStar (sensor i))
          S α φ) r' =
      φ r' + dt * (-normalVelocity B0 b0Hat κ₀ φ ε B dStar sensor S r' * ‖gradient φ r'‖ +
        α * EuclideanGeometry.euclideanDiv (gradient φ) r') := by
  rw [eulerLevelSetUpdate_def, miniBatchEvolutionRHS_eq_hjViscosity]

/-! ### 2. Paper CFL step-size formulas and repaired 3D Euclidean CFL condition -/

/-- Paper CFL denominator `vMax / min dx (min dy dz) + 2*α/dx^2 + 2*α/dy^2 + 2*α/dz^2`. -/
noncomputable def paperCflDenominator (vMax α dx dy dz : ℝ) : ℝ :=
  vMax / min dx (min dy dz) + 2 * α / dx ^ 2 + 2 * α / dy ^ 2 + 2 * α / dz ^ 2
lemma paperCflDenominator_def (vMax α dx dy dz : ℝ) :
    paperCflDenominator vMax α dx dy dz =
      vMax / min dx (min dy dz) + 2 * α / dx ^ 2 + 2 * α / dy ^ 2 + 2 * α / dz ^ 2 := rfl
@[simp, grind =] lemma paperCflDenominator_zero (dx dy dz : ℝ) :
    paperCflDenominator 0 0 dx dy dz = 0 := by simp [paperCflDenominator_def]

/-- `paperCflDenominator` is nonnegative when `0 ≤ vMax, α` and `0 < dx, dy, dz`. -/
theorem paperCflDenominator_nonneg {vMax α dx dy dz : ℝ}
    (hv : 0 ≤ vMax) (hα : 0 ≤ α) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    0 ≤ paperCflDenominator vMax α dx dy dz := by
  have hmin : 0 < min dx (min dy dz) := lt_min hdx (lt_min hdy hdz)
  rw [paperCflDenominator_def]; positivity

/-- `paperCflDenominator` is strictly positive when `0 ≤ vMax, α`, `0 < vMax ∨ 0 < α`, and
`0 < dx, dy, dz`. -/
theorem paperCflDenominator_pos {vMax α dx dy dz : ℝ}
    (hv : 0 ≤ vMax) (hα : 0 ≤ α) (hpos : 0 < vMax ∨ 0 < α)
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    0 < paperCflDenominator vMax α dx dy dz := by
  have hmin : 0 < min dx (min dy dz) := lt_min hdx (lt_min hdy hdz)
  rw [paperCflDenominator_def]
  rcases hpos with hv_pos | hα_pos
  · linarith [div_pos hv_pos hmin,
      show 0 ≤ 2 * α / dx ^ 2 + 2 * α / dy ^ 2 + 2 * α / dz ^ 2 by positivity]
  · linarith [div_nonneg hv hmin.le, show 0 < 2 * α / dx ^ 2 by positivity,
      show 0 ≤ 2 * α / dy ^ 2 + 2 * α / dz ^ 2 by positivity]

/-- Paper forward-Euler CFL condition (`0 < dx, dy, dz`, `0 ≤ dt, vMax, α`, and
`dt * paperCflDenominator vMax α dx dy dz < 1`). -/
def satisfiesPaperCFL (dt vMax α dx dy dz : ℝ) : Prop :=
  0 < dx ∧ 0 < dy ∧ 0 < dz ∧ 0 ≤ dt ∧ 0 ≤ vMax ∧ 0 ≤ α ∧
    dt * paperCflDenominator vMax α dx dy dz < 1
lemma satisfiesPaperCFL_def (dt vMax α dx dy dz : ℝ) :
    satisfiesPaperCFL dt vMax α dx dy dz =
      (0 < dx ∧ 0 < dy ∧ 0 < dz ∧ 0 ≤ dt ∧ 0 ≤ vMax ∧ 0 ≤ α ∧
        dt * paperCflDenominator vMax α dx dy dz < 1) := rfl
@[simp, grind =] lemma satisfiesPaperCFL_iff {dt vMax α dx dy dz : ℝ} :
    satisfiesPaperCFL dt vMax α dx dy dz ↔
      0 < dx ∧ 0 < dy ∧ 0 < dz ∧ 0 ≤ dt ∧ 0 ≤ vMax ∧ 0 ≤ α ∧
        dt * paperCflDenominator vMax α dx dy dz < 1 := Iff.rfl

/-- Viscous CFL step-size rule `C * (paperCflDenominator vMax α dx dy dz)⁻¹`. -/
noncomputable def cflStepSize (C vMax α dx dy dz : ℝ) : ℝ :=
  C * (paperCflDenominator vMax α dx dy dz)⁻¹
lemma cflStepSize_def (C vMax α dx dy dz : ℝ) :
    cflStepSize C vMax α dx dy dz = C * (paperCflDenominator vMax α dx dy dz)⁻¹ := rfl
@[simp, grind =] lemma cflStepSize_zero_left (vMax α dx dy dz : ℝ) :
    cflStepSize 0 vMax α dx dy dz = 0 := by simp [cflStepSize_def]

/-- Inviscid (`α = 0`) CFL step-size rule `C * (vMax / min dx (min dy dz))⁻¹`. -/
noncomputable def cflStepSizeInviscid (C vMax dx dy dz : ℝ) : ℝ :=
  C * (vMax / min dx (min dy dz))⁻¹
lemma cflStepSizeInviscid_def (C vMax dx dy dz : ℝ) :
    cflStepSizeInviscid C vMax dx dy dz = C * (vMax / min dx (min dy dz))⁻¹ := rfl
@[simp, grind =] lemma cflStepSizeInviscid_zero_left (vMax dx dy dz : ℝ) :
    cflStepSizeInviscid 0 vMax dx dy dz = 0 := by simp [cflStepSizeInviscid_def]

/-- Setting `α = 0` in `cflStepSize` recovers `cflStepSizeInviscid`. -/
@[simp, grind =] theorem cflStepSize_inviscid_eq (C vMax dx dy dz : ℝ) :
    cflStepSize C vMax 0 dx dy dz = cflStepSizeInviscid C vMax dx dy dz := by
  simp [cflStepSize_def, cflStepSizeInviscid_def, paperCflDenominator_def]

/-- For `0 < C`, `0 < vMax`, `0 ≤ α`, and `0 < dx, dy, dz`,
`cflStepSize C vMax α dx dy dz ≤ cflStepSizeInviscid C vMax dx dy dz`. -/
theorem cflStepSize_le_cflStepSizeInviscid {C vMax α dx dy dz : ℝ}
    (hC : 0 < C) (hv : 0 < vMax) (hα : 0 ≤ α) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    cflStepSize C vMax α dx dy dz ≤ cflStepSizeInviscid C vMax dx dy dz := by
  have hbase_pos : 0 < vMax / min dx (min dy dz) := div_pos hv (lt_min hdx (lt_min hdy hdz))
  have hle : vMax / min dx (min dy dz) ≤ paperCflDenominator vMax α dx dy dz := by
    rw [paperCflDenominator_def]
    linarith [show 0 ≤ 2 * α / dx ^ 2 + 2 * α / dy ^ 2 + 2 * α / dz ^ 2 by positivity]
  rw [cflStepSize_def, cflStepSizeInviscid_def]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hbase_pos hle) hC.le

/-- For `0 < C < 1`, `0 ≤ vMax, α`, `0 < vMax ∨ 0 < α`, and `0 < dx, dy, dz`,
`cflStepSize C vMax α dx dy dz` satisfies `satisfiesPaperCFL`. -/
theorem satisfiesPaperCFL_cflStepSize {C vMax α dx dy dz : ℝ}
    (hC0 : 0 < C) (hC1 : C < 1) (hv : 0 ≤ vMax) (hα : 0 ≤ α)
    (hpos : 0 < vMax ∨ 0 < α) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    satisfiesPaperCFL (cflStepSize C vMax α dx dy dz) vMax α dx dy dz := by
  have hD := paperCflDenominator_pos hv hα hpos hdx hdy hdz
  rw [satisfiesPaperCFL_iff, cflStepSize_def]
  refine ⟨hdx, hdy, hdz, mul_nonneg hC0.le (inv_nonneg.mpr hD.le), hv, hα, ?_⟩
  rwa [mul_assoc, inv_mul_cancel₀ hD.ne', mul_one]

/-- Sum of squared inverse mesh spacings `dx⁻¹ ^ 2 + dy⁻¹ ^ 2 + dz⁻¹ ^ 2`. -/
noncomputable def invSqSum (dx dy dz : ℝ) : ℝ := dx⁻¹ ^ 2 + dy⁻¹ ^ 2 + dz⁻¹ ^ 2
lemma invSqSum_def (dx dy dz : ℝ) : invSqSum dx dy dz = dx⁻¹ ^ 2 + dy⁻¹ ^ 2 + dz⁻¹ ^ 2 := rfl

/-- `invSqSum dx dy dz` is nonnegative for all `dx, dy, dz : ℝ`. -/
theorem invSqSum_nonneg (dx dy dz : ℝ) : 0 ≤ invSqSum dx dy dz := by rw [invSqSum_def]; positivity

/-- When `0 < dx`, `invSqSum dx dy dz` is strictly positive. -/
theorem invSqSum_pos {dx dy dz : ℝ} (hdx : 0 < dx) : 0 < invSqSum dx dy dz := by
  rw [invSqSum_def]
  linarith [show 0 < dx⁻¹ ^ 2 by positivity, show 0 ≤ dy⁻¹ ^ 2 + dz⁻¹ ^ 2 by positivity]

/-- Repaired 3D Euclidean CFL denominator `vMax * √(invSqSum) + 2 * α * invSqSum`. -/
noncomputable def euclideanCflDenominator (vMax α dx dy dz : ℝ) : ℝ :=
  vMax * √(invSqSum dx dy dz) + 2 * α * invSqSum dx dy dz
lemma euclideanCflDenominator_def (vMax α dx dy dz : ℝ) :
    euclideanCflDenominator vMax α dx dy dz =
      vMax * √(invSqSum dx dy dz) + 2 * α * invSqSum dx dy dz := rfl
@[simp, grind =] lemma euclideanCflDenominator_zero (dx dy dz : ℝ) :
    euclideanCflDenominator 0 0 dx dy dz = 0 := by simp [euclideanCflDenominator_def]

/-- `euclideanCflDenominator` is positive when `0 ≤ vMax, α`, `0 < vMax ∨ 0 < α`, and `0 < dx`. -/
theorem euclideanCflDenominator_pos {vMax α dx dy dz : ℝ}
    (hv : 0 ≤ vMax) (hα : 0 ≤ α) (hpos : 0 < vMax ∨ 0 < α) (hdx : 0 < dx) :
    0 < euclideanCflDenominator vMax α dx dy dz := by
  have hS := invSqSum_pos (dy := dy) (dz := dz) hdx
  have hsqrt : 0 < √(invSqSum dx dy dz) := Real.sqrt_pos.mpr hS
  rw [euclideanCflDenominator_def]
  rcases hpos with hv_pos | hα_pos
  · linarith [mul_pos hv_pos hsqrt, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα) hS.le]
  · linarith [mul_nonneg hv hsqrt.le, mul_pos (by linarith : 0 < 2 * α) hS]

/-- Repaired 3D Euclidean CFL condition (`0 < dx, dy, dz`, `0 ≤ dt, vMax, α`, and
`dt * euclideanCflDenominator vMax α dx dy dz ≤ 1`). -/
def satisfiesEuclideanCFL (dt vMax α dx dy dz : ℝ) : Prop :=
  0 < dx ∧ 0 < dy ∧ 0 < dz ∧ 0 ≤ dt ∧ 0 ≤ vMax ∧ 0 ≤ α ∧
    dt * euclideanCflDenominator vMax α dx dy dz ≤ 1
lemma satisfiesEuclideanCFL_def (dt vMax α dx dy dz : ℝ) :
    satisfiesEuclideanCFL dt vMax α dx dy dz =
      (0 < dx ∧ 0 < dy ∧ 0 < dz ∧ 0 ≤ dt ∧ 0 ≤ vMax ∧ 0 ≤ α ∧
        dt * euclideanCflDenominator vMax α dx dy dz ≤ 1) := rfl
@[simp, grind =] lemma satisfiesEuclideanCFL_iff {dt vMax α dx dy dz : ℝ} :
    satisfiesEuclideanCFL dt vMax α dx dy dz ↔
      0 < dx ∧ 0 < dy ∧ 0 < dz ∧ 0 ≤ dt ∧ 0 ≤ vMax ∧ 0 ≤ α ∧
        dt * euclideanCflDenominator vMax α dx dy dz ≤ 1 := Iff.rfl

private lemma inv_min_three_lt_sqrt_invSqSum {dx dy dz : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    (min dx (min dy dz))⁻¹ < √(invSqSum dx dy dz) := by
  have hmin_pos : 0 < min dx (min dy dz) := lt_min hdx (lt_min hdy hdz)
  have hsq_lt : (min dx (min dy dz))⁻¹ ^ 2 < invSqSum dx dy dz := by
    rw [invSqSum_def]
    rcases min_choice dx (min dy dz) with h1 | h1
    · rw [h1]; linarith [show 0 < dy⁻¹ ^ 2 + dz⁻¹ ^ 2 by positivity]
    · rw [h1]
      rcases min_choice dy dz with h2 | h2
      · rw [h2]; linarith [show 0 < dx⁻¹ ^ 2 + dz⁻¹ ^ 2 by positivity]
      · rw [h2]; linarith [show 0 < dx⁻¹ ^ 2 + dy⁻¹ ^ 2 by positivity]
  calc (min dx (min dy dz))⁻¹
      = √((min dx (min dy dz))⁻¹ ^ 2) := (Real.sqrt_sq (inv_nonneg.mpr hmin_pos.le)).symm
    _ < √(invSqSum dx dy dz) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt

private lemma paperCflViscous_eq (α dx dy dz : ℝ) :
    2 * α / dx ^ 2 + 2 * α / dy ^ 2 + 2 * α / dz ^ 2 = 2 * α * invSqSum dx dy dz := by
  rw [invSqSum_def]; simp only [div_eq_mul_inv, inv_pow]; ring

/-- For `0 ≤ vMax` and `0 < dx, dy, dz`, `paperCflDenominator ≤ euclideanCflDenominator`. -/
theorem paperCflDenominator_le_euclideanCflDenominator {vMax : ℝ} (α : ℝ) {dx dy dz : ℝ}
    (hv : 0 ≤ vMax) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    paperCflDenominator vMax α dx dy dz ≤ euclideanCflDenominator vMax α dx dy dz := by
  have hlt := inv_min_three_lt_sqrt_invSqSum hdx hdy hdz
  have hvisc := paperCflViscous_eq α dx dy dz
  rw [paperCflDenominator_def, euclideanCflDenominator_def, div_eq_mul_inv (a := vMax)]
  linarith [mul_le_mul_of_nonneg_left hlt.le hv]

/-- For `0 < vMax` and `0 < dx, dy, dz`, `paperCflDenominator < euclideanCflDenominator`. -/
theorem paperCflDenominator_lt_euclideanCflDenominator {vMax : ℝ} (α : ℝ) {dx dy dz : ℝ}
    (hv : 0 < vMax) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    paperCflDenominator vMax α dx dy dz < euclideanCflDenominator vMax α dx dy dz := by
  have hlt := inv_min_three_lt_sqrt_invSqSum hdx hdy hdz
  have hvisc := paperCflViscous_eq α dx dy dz
  rw [paperCflDenominator_def, euclideanCflDenominator_def, div_eq_mul_inv (a := vMax)]
  linarith [mul_lt_mul_of_pos_left hlt hv]

/-- Under `dt * euclideanCflDenominator vMax α dx dy dz < 1`, `satisfiesEuclideanCFL` implies
`satisfiesPaperCFL`. -/
theorem satisfiesPaperCFL_of_satisfiesEuclideanCFL_of_lt_one {dt vMax α dx dy dz : ℝ}
    (hcfl : satisfiesEuclideanCFL dt vMax α dx dy dz)
    (hlt : dt * euclideanCflDenominator vMax α dx dy dz < 1) :
    satisfiesPaperCFL dt vMax α dx dy dz := by
  obtain ⟨hdx, hdy, hdz, hdt, hv, hα, -⟩ := hcfl
  exact ⟨hdx, hdy, hdz, hdt, hv, hα, (mul_le_mul_of_nonneg_left
    (paperCflDenominator_le_euclideanCflDenominator α hv hdx hdy hdz) hdt).trans_lt hlt⟩

/-- When `0 < dt` and `0 < vMax`, `satisfiesEuclideanCFL` strictly implies `satisfiesPaperCFL`. -/
theorem satisfiesPaperCFL_of_satisfiesEuclideanCFL_of_pos {dt vMax α dx dy dz : ℝ}
    (hcfl : satisfiesEuclideanCFL dt vMax α dx dy dz) (hdt : 0 < dt) (hv : 0 < vMax) :
    satisfiesPaperCFL dt vMax α dx dy dz := by
  obtain ⟨hdx, hdy, hdz, hdt0, hv0, hα, hle⟩ := hcfl
  exact ⟨hdx, hdy, hdz, hdt0, hv0, hα, (mul_lt_mul_of_pos_left
    (paperCflDenominator_lt_euclideanCflDenominator α hv hdx hdy hdz) hdt).trans_le hle⟩

/-! ### 3. 3D finite-difference stencils, Godunov upwind + Laplacian, and min-max principle -/

/-- Forward finite difference `(u(i + 1, j, k) - u(i, j, k)) / dx` along the `x`-axis. -/
noncomputable def fwdDiffX (dx : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (u (p.1 + 1, p.2.1, p.2.2) - u p) / dx
lemma fwdDiffX_def (dx : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    fwdDiffX dx u p = (u (p.1 + 1, p.2.1, p.2.2) - u p) / dx := rfl
/-- Backward finite difference `(u(i, j, k) - u(i - 1, j, k)) / dx` along the `x`-axis. -/
noncomputable def bwdDiffX (dx : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (u p - u (p.1 - 1, p.2.1, p.2.2)) / dx
lemma bwdDiffX_def (dx : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    bwdDiffX dx u p = (u p - u (p.1 - 1, p.2.1, p.2.2)) / dx := rfl
/-- Forward finite difference `(u(i, j + 1, k) - u(i, j, k)) / dy` along the `y`-axis. -/
noncomputable def fwdDiffY (dy : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (u (p.1, p.2.1 + 1, p.2.2) - u p) / dy
lemma fwdDiffY_def (dy : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    fwdDiffY dy u p = (u (p.1, p.2.1 + 1, p.2.2) - u p) / dy := rfl
/-- Backward finite difference `(u(i, j, k) - u(i, j - 1, k)) / dy` along the `y`-axis. -/
noncomputable def bwdDiffY (dy : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (u p - u (p.1, p.2.1 - 1, p.2.2)) / dy
lemma bwdDiffY_def (dy : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    bwdDiffY dy u p = (u p - u (p.1, p.2.1 - 1, p.2.2)) / dy := rfl
/-- Forward finite difference `(u(i, j, k + 1) - u(i, j, k)) / dz` along the `z`-axis. -/
noncomputable def fwdDiffZ (dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (u (p.1, p.2.1, p.2.2 + 1) - u p) / dz
lemma fwdDiffZ_def (dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    fwdDiffZ dz u p = (u (p.1, p.2.1, p.2.2 + 1) - u p) / dz := rfl
/-- Backward finite difference `(u(i, j, k) - u(i, j, k - 1)) / dz` along the `z`-axis. -/
noncomputable def bwdDiffZ (dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (u p - u (p.1, p.2.1, p.2.2 - 1)) / dz
lemma bwdDiffZ_def (dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    bwdDiffZ dz u p = (u p - u (p.1, p.2.1, p.2.2 - 1)) / dz := rfl

/-- Standard 7-point second-order centered finite-difference Laplacian on `ℤ × ℤ × ℤ → ℝ`. -/
noncomputable def discreteLaplacian3D (dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ)
    (p : ℤ × ℤ × ℤ) : ℝ :=
  (u (p.1 + 1, p.2.1, p.2.2) - 2 * u p + u (p.1 - 1, p.2.1, p.2.2)) / dx ^ 2 +
    (u (p.1, p.2.1 + 1, p.2.2) - 2 * u p + u (p.1, p.2.1 - 1, p.2.2)) / dy ^ 2 +
    (u (p.1, p.2.1, p.2.2 + 1) - 2 * u p + u (p.1, p.2.1, p.2.2 - 1)) / dz ^ 2
lemma discreteLaplacian3D_def (dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    discreteLaplacian3D dx dy dz u p =
      (u (p.1 + 1, p.2.1, p.2.2) - 2 * u p + u (p.1 - 1, p.2.1, p.2.2)) / dx ^ 2 +
        (u (p.1, p.2.1 + 1, p.2.2) - 2 * u p + u (p.1, p.2.1 - 1, p.2.2)) / dy ^ 2 +
        (u (p.1, p.2.1, p.2.2 + 1) - 2 * u p + u (p.1, p.2.1, p.2.2 - 1)) / dz ^ 2 := rfl
@[simp] lemma discreteLaplacian3D_const (dx dy dz c : ℝ) (p : ℤ × ℤ × ℤ) :
    discreteLaplacian3D dx dy dz (fun _ ↦ c) p = 0 := by rw [discreteLaplacian3D_def]; ring

/-- Single-axis Osher–Fedkiw Godunov upwind squared derivative for speed `s` and `(a, b)`. -/
noncomputable def godunovAxisSq (s a b : ℝ) : ℝ :=
  if 0 ≤ s then max (max a 0) (max (-b) 0) ^ 2 else max (max (-a) 0) (max b 0) ^ 2
lemma godunovAxisSq_def (s a b : ℝ) :
    godunovAxisSq s a b =
      if 0 ≤ s then max (max a 0) (max (-b) 0) ^ 2 else max (max (-a) 0) (max b 0) ^ 2 := rfl
@[simp, grind =] lemma godunovAxisSq_zero_zero (s : ℝ) : godunovAxisSq s 0 0 = 0 := by
  by_cases hs : 0 ≤ s <;> simp [godunovAxisSq_def, hs]

private lemma godunovAxisSq_same (s g : ℝ) : godunovAxisSq s g g = g ^ 2 := by
  have hmax : max (max g 0) (max (-g) 0) = |g| := by
    refine le_antisymm (max_le (max_le (le_abs_self g) (abs_nonneg g))
      (max_le (neg_le_abs g) (abs_nonneg g))) ?_
    rcases le_total 0 g with hg | hg
    · rw [abs_of_nonneg hg]; exact le_max_of_le_left (le_max_left g 0)
    · rw [abs_of_nonpos hg]; exact le_max_of_le_right (le_max_left (-g) 0)
  rw [godunovAxisSq_def]; split_ifs
  · rw [hmax, sq_abs]
  · rw [max_comm, hmax, sq_abs]

/-- Three-dimensional Osher–Fedkiw Godunov upwind approximation to `‖∇u‖` for normal speed `v`. -/
noncomputable def godunovUpwindNorm (v dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ)
    (p : ℤ × ℤ × ℤ) : ℝ :=
  √(godunovAxisSq v (bwdDiffX dx u p) (fwdDiffX dx u p) +
    godunovAxisSq v (bwdDiffY dy u p) (fwdDiffY dy u p) +
    godunovAxisSq v (bwdDiffZ dz u p) (fwdDiffZ dz u p))
lemma godunovUpwindNorm_def (v dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    godunovUpwindNorm v dx dy dz u p =
      √(godunovAxisSq v (bwdDiffX dx u p) (fwdDiffX dx u p) +
        godunovAxisSq v (bwdDiffY dy u p) (fwdDiffY dy u p) +
        godunovAxisSq v (bwdDiffZ dz u p) (fwdDiffZ dz u p)) := rfl
@[simp] lemma godunovUpwindNorm_const (v dx dy dz c : ℝ) (p : ℤ × ℤ × ℤ) :
    godunovUpwindNorm v dx dy dz (fun _ ↦ c) p = 0 := by
  simp [godunovUpwindNorm_def, bwdDiffX_def, fwdDiffX_def, bwdDiffY_def, fwdDiffY_def,
    bwdDiffZ_def, fwdDiffZ_def]

/-- Explicit forward-Euler 3D Hamilton–Jacobi viscosity step combining Godunov upwind and
7-point centered Laplacian. -/
noncomputable def hjGodunovStep (v α dt dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ)
    (p : ℤ × ℤ × ℤ) : ℝ :=
  u p + dt * (-v * godunovUpwindNorm v dx dy dz u p + α * discreteLaplacian3D dx dy dz u p)
lemma hjGodunovStep_def (v α dt dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    hjGodunovStep v α dt dx dy dz u p =
      u p + dt * (-v * godunovUpwindNorm v dx dy dz u p + α * discreteLaplacian3D dx dy dz u p) :=
  rfl
@[simp, grind =] lemma hjGodunovStep_zero_dt (v α dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ)
    (p : ℤ × ℤ × ℤ) : hjGodunovStep v α 0 dx dy dz u p = u p := by simp [hjGodunovStep_def]
@[simp] lemma hjGodunovStep_const (v α dt dx dy dz c : ℝ) (p : ℤ × ℤ × ℤ) :
    hjGodunovStep v α dt dx dy dz (fun _ ↦ c) p = c := by simp [hjGodunovStep_def]

/-- Exact consistency of `discreteLaplacian3D` on affine grid functions for `0 < dx, dy, dz`. -/
theorem discreteLaplacian3D_affine (gx gy gz c : ℝ) {dx dy dz : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) (p : ℤ × ℤ × ℤ) :
    discreteLaplacian3D dx dy dz
        (fun q : ℤ × ℤ × ℤ ↦
          gx * ((q.1 : ℝ) * dx) + gy * ((q.2.1 : ℝ) * dy) + gz * ((q.2.2 : ℝ) * dz) + c) p = 0 := by
  rw [discreteLaplacian3D_def]; push_cast; field_simp [hdx.ne', hdy.ne', hdz.ne']; ring

/-- Exact consistency of `godunovUpwindNorm` on affine grid functions for `0 < dx, dy, dz`. -/
theorem godunovUpwindNorm_affine (v gx gy gz c : ℝ) {dx dy dz : ℝ}
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) (p : ℤ × ℤ × ℤ) :
    godunovUpwindNorm v dx dy dz
        (fun q : ℤ × ℤ × ℤ ↦
          gx * ((q.1 : ℝ) * dx) + gy * ((q.2.1 : ℝ) * dy) + gz * ((q.2.2 : ℝ) * dz) + c) p =
      √(gx ^ 2 + gy ^ 2 + gz ^ 2) := by
  let u : ℤ × ℤ × ℤ → ℝ := fun q ↦
    gx * ((q.1 : ℝ) * dx) + gy * ((q.2.1 : ℝ) * dy) + gz * ((q.2.2 : ℝ) * dz) + c
  have hbx : bwdDiffX dx u p = gx := by dsimp [u, bwdDiffX]; push_cast; field_simp [hdx.ne']; ring
  have hfx : fwdDiffX dx u p = gx := by dsimp [u, fwdDiffX]; push_cast; field_simp [hdx.ne']; ring
  have hby : bwdDiffY dy u p = gy := by dsimp [u, bwdDiffY]; push_cast; field_simp [hdy.ne']; ring
  have hfy : fwdDiffY dy u p = gy := by dsimp [u, fwdDiffY]; push_cast; field_simp [hdy.ne']; ring
  have hbz : bwdDiffZ dz u p = gz := by dsimp [u, bwdDiffZ]; push_cast; field_simp [hdz.ne']; ring
  have hfz : fwdDiffZ dz u p = gz := by dsimp [u, fwdDiffZ]; push_cast; field_simp [hdz.ne']; ring
  change godunovUpwindNorm v dx dy dz u p = _
  rw [godunovUpwindNorm_def, hbx, hfx, hby, hfy, hbz, hfz,
    godunovAxisSq_same, godunovAxisSq_same, godunovAxisSq_same]

/-- Seven-point axial stencil `{p, p ± e_x, p ± e_y, p ± e_z}` around `p ∈ ℤ × ℤ × ℤ`. -/
def stencil3D (p : ℤ × ℤ × ℤ) : Finset (ℤ × ℤ × ℤ) :=
  {p, (p.1 + 1, p.2.1, p.2.2), (p.1 - 1, p.2.1, p.2.2),
    (p.1, p.2.1 + 1, p.2.2), (p.1, p.2.1 - 1, p.2.2),
    (p.1, p.2.1, p.2.2 + 1), (p.1, p.2.1, p.2.2 - 1)}
lemma stencil3D_def (p : ℤ × ℤ × ℤ) :
    stencil3D p =
      {p, (p.1 + 1, p.2.1, p.2.2), (p.1 - 1, p.2.1, p.2.2),
        (p.1, p.2.1 + 1, p.2.2), (p.1, p.2.1 - 1, p.2.2),
        (p.1, p.2.1, p.2.2 + 1), (p.1, p.2.1, p.2.2 - 1)} := rfl
@[simp, grind =] lemma mem_stencil3D_iff {p q : ℤ × ℤ × ℤ} :
    q ∈ stencil3D p ↔
      q = p ∨ q = (p.1 + 1, p.2.1, p.2.2) ∨ q = (p.1 - 1, p.2.1, p.2.2) ∨
        q = (p.1, p.2.1 + 1, p.2.2) ∨ q = (p.1, p.2.1 - 1, p.2.2) ∨
        q = (p.1, p.2.1, p.2.2 + 1) ∨ q = (p.1, p.2.1, p.2.2 - 1) := by simp [stencil3D_def]
lemma stencil3D_nonempty (p : ℤ × ℤ × ℤ) : (stencil3D p).Nonempty := ⟨p, by simp⟩

/-- Minimum of `u` across the 7-point stencil `stencil3D p`. -/
noncomputable def stencilMin3D (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (stencil3D p).inf' (stencil3D_nonempty p) u
lemma stencilMin3D_def (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    stencilMin3D u p = (stencil3D p).inf' (stencil3D_nonempty p) u := rfl
lemma stencilMin3D_le_of_mem {u : ℤ × ℤ × ℤ → ℝ} {p q : ℤ × ℤ × ℤ} (hq : q ∈ stencil3D p) :
    stencilMin3D u p ≤ u q := Finset.inf'_le u hq

/-- Maximum of `u` across the 7-point stencil `stencil3D p`. -/
noncomputable def stencilMax3D (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) : ℝ :=
  (stencil3D p).sup' (stencil3D_nonempty p) u
lemma stencilMax3D_def (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    stencilMax3D u p = (stencil3D p).sup' (stencil3D_nonempty p) u := rfl
lemma le_stencilMax3D_of_mem {u : ℤ × ℤ × ℤ → ℝ} {p q : ℤ × ℤ × ℤ} (hq : q ∈ stencil3D p) :
    u q ≤ stencilMax3D u p := Finset.le_sup' u hq

private lemma hjGodunovStep_sub_const (v α dt dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ)
    (c : ℝ) (p : ℤ × ℤ × ℤ) :
    hjGodunovStep v α dt dx dy dz (fun q ↦ u q - c) p =
      hjGodunovStep v α dt dx dy dz u p - c := by
  have hgn : godunovUpwindNorm v dx dy dz (fun q ↦ u q - c) p =
      godunovUpwindNorm v dx dy dz u p := by
    simp only [godunovUpwindNorm_def, bwdDiffX_def, fwdDiffX_def, bwdDiffY_def, fwdDiffY_def,
      bwdDiffZ_def, fwdDiffZ_def, sub_sub_sub_cancel_right]
  have hlap : discreteLaplacian3D dx dy dz (fun q ↦ u q - c) p =
      discreteLaplacian3D dx dy dz u p := by
    rw [discreteLaplacian3D_def, discreteLaplacian3D_def]; ring
  rw [hjGodunovStep_def, hjGodunovStep_def, hgn, hlap]; ring

private lemma godunovAxisSq_neg_of_ne_zero {v : ℝ} (hv : v ≠ 0) (a b : ℝ) :
    godunovAxisSq (-v) (-a) (-b) = godunovAxisSq v a b := by
  rcases lt_or_gt_of_ne hv with hlt | hgt
  · simp [godunovAxisSq_def, show 0 ≤ -v by linarith, not_le.mpr hlt]
  · simp [godunovAxisSq_def, hgt.le, show ¬ (0 ≤ -v) by linarith]

private lemma hjGodunovStep_neg (v α dt dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    hjGodunovStep (-v) α dt dx dy dz (fun q ↦ -u q) p =
      -hjGodunovStep v α dt dx dy dz u p := by
  have hlap : discreteLaplacian3D dx dy dz (fun q ↦ -u q) p =
      -discreteLaplacian3D dx dy dz u p := by
    rw [discreteLaplacian3D_def, discreteLaplacian3D_def]; ring
  by_cases hv : v = 0
  · subst hv; rw [hjGodunovStep_def, hjGodunovStep_def, hlap]; ring
  · have hgn : godunovUpwindNorm (-v) dx dy dz (fun q ↦ -u q) p =
        godunovUpwindNorm v dx dy dz u p := by
      have hneg_sub : ∀ x y h : ℝ, (-x - -y) / h = -((x - y) / h) := fun _ _ _ ↦ by ring
      simp only [godunovUpwindNorm_def, bwdDiffX_def, fwdDiffX_def, bwdDiffY_def, fwdDiffY_def,
        bwdDiffZ_def, fwdDiffZ_def, hneg_sub, godunovAxisSq_neg_of_ne_zero hv]
    rw [hjGodunovStep_def, hjGodunovStep_def, hgn, hlap]; ring

private lemma godunovAxisSq_le_of_nonneg {v h w0 wm wp : ℝ}
    (hv : 0 ≤ v) (hh : 0 < h) (hw0 : 0 ≤ w0) (hwm : 0 ≤ wm) (hwp : 0 ≤ wp) :
    godunovAxisSq v ((w0 - wm) / h) ((wp - w0) / h) ≤ w0 ^ 2 * h⁻¹ ^ 2 := by
  have h1 : (w0 - wm) / h ≤ w0 * h⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hh.le)
  have h2 : -((wp - w0) / h) ≤ w0 * h⁻¹ := by
    rw [← neg_div, neg_sub, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hh.le)
  have h0 : 0 ≤ w0 * h⁻¹ := mul_nonneg hw0 (inv_nonneg.mpr hh.le)
  have hm : max (max ((w0 - wm) / h) 0) (max (-((wp - w0) / h)) 0) ≤ w0 * h⁻¹ :=
    max_le (max_le h1 h0) (max_le h2 h0)
  have hm_nonneg : 0 ≤ max (max ((w0 - wm) / h) 0) (max (-((wp - w0) / h)) 0) :=
    le_trans (le_max_right _ 0) (le_max_left _ _)
  simp only [godunovAxisSq_def, hv, ↓reduceIte, ← mul_pow]
  exact pow_le_pow_left₀ hm_nonneg hm 2

private lemma hjGodunovStep_nonneg {v α dt dx dy dz : ℝ}
    (hcfl : satisfiesEuclideanCFL dt |v| α dx dy dz)
    {w : ℤ × ℤ × ℤ → ℝ} {p : ℤ × ℤ × ℤ} (hw : ∀ q ∈ stencil3D p, 0 ≤ w q) :
    0 ≤ hjGodunovStep v α dt dx dy dz w p := by
  obtain ⟨hdx, hdy, hdz, hdt, -, hα, hbound⟩ := hcfl
  have hw0 : 0 ≤ w p := hw p (by simp)
  have hlap_ge : -2 * w p * invSqSum dx dy dz ≤ discreteLaplacian3D dx dy dz w p := by
    have hxp := hw (p.1 + 1, p.2.1, p.2.2) (by simp)
    have hxm := hw (p.1 - 1, p.2.1, p.2.2) (by simp)
    have hyp := hw (p.1, p.2.1 + 1, p.2.2) (by simp)
    have hym := hw (p.1, p.2.1 - 1, p.2.2) (by simp)
    have hzp := hw (p.1, p.2.1, p.2.2 + 1) (by simp)
    have hzm := hw (p.1, p.2.1, p.2.2 - 1) (by simp)
    have hrest : 0 ≤ (w (p.1 + 1, p.2.1, p.2.2) + w (p.1 - 1, p.2.1, p.2.2)) / dx ^ 2 +
        (w (p.1, p.2.1 + 1, p.2.2) + w (p.1, p.2.1 - 1, p.2.2)) / dy ^ 2 +
        (w (p.1, p.2.1, p.2.2 + 1) + w (p.1, p.2.1, p.2.2 - 1)) / dz ^ 2 := by positivity
    have hsplit : discreteLaplacian3D dx dy dz w p = -2 * w p * invSqSum dx dy dz +
        ((w (p.1 + 1, p.2.1, p.2.2) + w (p.1 - 1, p.2.1, p.2.2)) / dx ^ 2 +
          (w (p.1, p.2.1 + 1, p.2.2) + w (p.1, p.2.1 - 1, p.2.2)) / dy ^ 2 +
          (w (p.1, p.2.1, p.2.2 + 1) + w (p.1, p.2.1, p.2.2 - 1)) / dz ^ 2) := by
      rw [discreteLaplacian3D_def, invSqSum_def]; simp only [div_eq_mul_inv, inv_pow]; ring
    linarith
  rcases le_or_gt v 0 with hv | hv
  · have hadv_nonneg : 0 ≤ -v * godunovUpwindNorm v dx dy dz w p :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hvisc_cfl : dt * (2 * α * invSqSum dx dy dz) ≤ 1 := by
      rw [euclideanCflDenominator_def] at hbound
      linarith [show 0 ≤ dt * (|v| * √(invSqSum dx dy dz)) by positivity]
    rw [hjGodunovStep_def]; nlinarith [mul_le_mul_of_nonneg_left hlap_ge hα]
  · have hx_le := godunovAxisSq_le_of_nonneg hv.le hdx hw0
      (hw (p.1 - 1, p.2.1, p.2.2) (by simp)) (hw (p.1 + 1, p.2.1, p.2.2) (by simp))
    have hy_le := godunovAxisSq_le_of_nonneg hv.le hdy hw0
      (hw (p.1, p.2.1 - 1, p.2.2) (by simp)) (hw (p.1, p.2.1 + 1, p.2.2) (by simp))
    have hz_le := godunovAxisSq_le_of_nonneg hv.le hdz hw0
      (hw (p.1, p.2.1, p.2.2 - 1) (by simp)) (hw (p.1, p.2.1, p.2.2 + 1) (by simp))
    have hgn_le : godunovUpwindNorm v dx dy dz w p ≤ w p * √(invSqSum dx dy dz) := by
      rw [godunovUpwindNorm_def, bwdDiffX_def, fwdDiffX_def, bwdDiffY_def, fwdDiffY_def,
        bwdDiffZ_def, fwdDiffZ_def]
      refine (Real.sqrt_le_sqrt (y := w p ^ 2 * invSqSum dx dy dz)
        (by rw [invSqSum_def]; linarith)).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hw0]
    rw [abs_of_pos hv, euclideanCflDenominator_def] at hbound
    rw [hjGodunovStep_def]
    nlinarith [mul_le_mul_of_nonneg_left hgn_le hv.le, mul_le_mul_of_nonneg_left hlap_ge hα]

/-- Unconditional discrete minimum and maximum principle for `hjGodunovStep`: if
`satisfiesEuclideanCFL dt |v| α dx dy dz` holds and `u` maps all 7 points of `stencil3D p` into
`[m, M]`, then `hjGodunovStep v α dt dx dy dz u p ∈ [m, M]`. -/
theorem hjGodunovStep_mem_Icc {v α dt dx dy dz : ℝ}
    (hcfl : satisfiesEuclideanCFL dt |v| α dx dy dz)
    {u : ℤ × ℤ × ℤ → ℝ} {p : ℤ × ℤ × ℤ} {m M : ℝ}
    (hu : ∀ q ∈ stencil3D p, u q ∈ Set.Icc m M) :
    hjGodunovStep v α dt dx dy dz u p ∈ Set.Icc m M := by
  constructor
  · have hlow := hjGodunovStep_nonneg hcfl (w := fun q ↦ u q - m)
      (fun q hq ↦ sub_nonneg.mpr (hu q hq).1)
    rw [hjGodunovStep_sub_const] at hlow; linarith
  · have hcfl_neg : satisfiesEuclideanCFL dt |-v| α dx dy dz := by rwa [abs_neg]
    have hupp := hjGodunovStep_nonneg hcfl_neg (w := fun q ↦ -u q - (-M))
      (fun q hq ↦ by linarith [(hu q hq).2])
    rw [hjGodunovStep_sub_const, hjGodunovStep_neg] at hupp; linarith

/-- Local stencil min-max bound: under `satisfiesEuclideanCFL dt |v| α dx dy dz`,
`hjGodunovStep v α dt dx dy dz u p` lies in `[stencilMin3D u p, stencilMax3D u p]`. -/
theorem hjGodunovStep_mem_stencilIcc {v α dt dx dy dz : ℝ}
    (hcfl : satisfiesEuclideanCFL dt |v| α dx dy dz)
    (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    hjGodunovStep v α dt dx dy dz u p ∈ Set.Icc (stencilMin3D u p) (stencilMax3D u p) :=
  hjGodunovStep_mem_Icc hcfl fun _ hq ↦ ⟨stencilMin3D_le_of_mem hq, le_stencilMax3D_of_mem hq⟩

/-! ### 4. Erratum 3 counterexamples for Godunov Hamilton–Jacobi and diagonal upwind advection -/

/-- Discrete unit peak `unitPyramid3D p = 1` at `p = (0, 0, 0)` and `0` elsewhere on `ℤ³`. -/
noncomputable def unitPyramid3D (p : ℤ × ℤ × ℤ) : ℝ := if p = (0, 0, 0) then 1 else 0
lemma unitPyramid3D_def (p : ℤ × ℤ × ℤ) :
    unitPyramid3D p = if p = (0, 0, 0) then 1 else 0 := rfl
@[simp, grind =] lemma unitPyramid3D_zero : unitPyramid3D (0, 0, 0) = 1 := rfl
lemma unitPyramid3D_of_ne {p : ℤ × ℤ × ℤ} (hp : p ≠ (0, 0, 0)) : unitPyramid3D p = 0 := by
  simp [unitPyramid3D_def, hp]

/-- `unitPyramid3D` takes values in `[0, 1]` at every lattice point `q ∈ ℤ³`. -/
theorem unitPyramid3D_mem_Icc (q : ℤ × ℤ × ℤ) : unitPyramid3D q ∈ Set.Icc 0 1 := by
  by_cases hq : q = (0, 0, 0) <;> simp [unitPyramid3D_def, hq]

/-- `dt = 3 / 5` satisfies `satisfiesPaperCFL (3 / 5) 1 0 1 1 1` on the unit 3D grid. -/
theorem satisfiesPaperCFL_three_fifths : satisfiesPaperCFL (3 / 5) 1 0 1 1 1 := by
  rw [satisfiesPaperCFL_iff, paperCflDenominator_def]; norm_num

/-- At `(0, 0, 0)` with `v = 1, α = 0, dt = 3 / 5, dx = dy = dz = 1`, `hjGodunovStep` evaluates to
`1 - (3 / 5) * √3` on `unitPyramid3D`. -/
theorem hjGodunovStep_unitPyramid3D_eq :
    hjGodunovStep 1 0 (3 / 5) 1 1 1 unitPyramid3D (0, 0, 0) = 1 - (3 / 5) * √3 := by
  norm_num [hjGodunovStep_def, godunovUpwindNorm_def, godunovAxisSq_def, bwdDiffX_def,
    fwdDiffX_def, bwdDiffY_def, fwdDiffY_def, bwdDiffZ_def, fwdDiffZ_def, unitPyramid3D_def]
  ring

/-- Despite `satisfiesPaperCFL (3 / 5) 1 0 1 1 1` and `unitPyramid3D q ∈ [0, 1]`, `hjGodunovStep`
overshoots `[0, 1]` to a strictly negative value at `(0, 0, 0)`. -/
theorem hjGodunovStep_unitPyramid3D_neg :
    hjGodunovStep 1 0 (3 / 5) 1 1 1 unitPyramid3D (0, 0, 0) < 0 := by
  rw [hjGodunovStep_unitPyramid3D_eq]
  have hsq : (1 : ℝ) ^ 2 < ((3 / 5 : ℝ) * √3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [show (0 : ℝ) ≤ (3 / 5 : ℝ) * √3 by positivity]

/-- Disproof of the universal 3D discrete min-max principle under `satisfiesPaperCFL`. -/
theorem not_hjGodunovStep_mem_Icc_of_satisfiesPaperCFL :
    ¬ ∀ (v α dt dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) (m M : ℝ),
        satisfiesPaperCFL dt |v| α dx dy dz →
        (∀ q ∈ stencil3D p, u q ∈ Set.Icc m M) →
        hjGodunovStep v α dt dx dy dz u p ∈ Set.Icc m M := by
  intro hall
  have hcfl : satisfiesPaperCFL (3 / 5) |(1 : ℝ)| 0 1 1 1 := by
    rw [abs_of_pos one_pos]; exact satisfiesPaperCFL_three_fifths
  exact not_lt_of_ge
    (hall 1 0 (3 / 5) 1 1 1 unitPyramid3D (0, 0, 0) 0 1 hcfl
      (fun q _ ↦ unitPyramid3D_mem_Icc q)).1
    hjGodunovStep_unitPyramid3D_neg

/-- Explicit upwind forward-Euler step for constant-coefficient linear advection with unit speed
along the unit mesh-diagonal normal `(dx⁻¹, dy⁻¹, dz⁻¹) / √(invSqSum dx dy dz)`. -/
noncomputable def linearDiagonalUpwindStep (dt dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ)
    (p : ℤ × ℤ × ℤ) : ℝ :=
  u p - dt * ((√(invSqSum dx dy dz))⁻¹ *
    (bwdDiffX dx u p / dx + bwdDiffY dy u p / dy + bwdDiffZ dz u p / dz))
lemma linearDiagonalUpwindStep_def (dt dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) :
    linearDiagonalUpwindStep dt dx dy dz u p =
      u p - dt * ((√(invSqSum dx dy dz))⁻¹ *
        (bwdDiffX dx u p / dx + bwdDiffY dy u p / dy + bwdDiffZ dz u p / dz)) := rfl
@[simp, grind =] lemma linearDiagonalUpwindStep_zero_dt (dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ)
    (p : ℤ × ℤ × ℤ) : linearDiagonalUpwindStep 0 dx dy dz u p = u p := by
  simp [linearDiagonalUpwindStep_def]

private lemma abs_convex4_le {w0 wx wy wz u0 ux uy uz B : ℝ}
    (h0 : 0 ≤ w0) (hx : 0 ≤ wx) (hy : 0 ≤ wy) (hz : 0 ≤ wz) (hsum : w0 + wx + wy + wz = 1)
    (hu0 : |u0| ≤ B) (hux : |ux| ≤ B) (huy : |uy| ≤ B) (huz : |uz| ≤ B) :
    |w0 * u0 + wx * ux + wy * uy + wz * uz| ≤ B := by
  rw [abs_le] at hu0 hux huy huz ⊢
  constructor <;> nlinarith

/-- Under `satisfiesEuclideanCFL dt 1 0 dx dy dz`, `linearDiagonalUpwindStep` is
`ℓ^∞`-contractive. -/
theorem abs_linearDiagonalUpwindStep_le {dt dx dy dz B : ℝ}
    (hcfl : satisfiesEuclideanCFL dt 1 0 dx dy dz)
    {u : ℤ × ℤ × ℤ → ℝ} (hu : ∀ q, |u q| ≤ B) (p : ℤ × ℤ × ℤ) :
    |linearDiagonalUpwindStep dt dx dy dz u p| ≤ B := by
  obtain ⟨hdx, hdy, hdz, hdt, -, -, hbound⟩ := hcfl
  simp only [euclideanCflDenominator_def, one_mul, mul_zero, zero_mul, add_zero] at hbound
  set S : ℝ := invSqSum dx dy dz
  have hS_pos : 0 < S := invSqSum_pos hdx
  have hsqrt_pos : 0 < √S := Real.sqrt_pos.mpr hS_pos
  have hS_div : (√S)⁻¹ * S = √S := by
    calc (√S)⁻¹ * S = (√S)⁻¹ * (√S * √S) := by rw [Real.mul_self_sqrt hS_pos.le]
      _ = ((√S)⁻¹ * √S) * √S := by ring
      _ = √S := by rw [inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  have hconv : linearDiagonalUpwindStep dt dx dy dz u p =
      (1 - dt * √S) * u p + (dt * (√S)⁻¹ * dx⁻¹ ^ 2) * u (p.1 - 1, p.2.1, p.2.2) +
        (dt * (√S)⁻¹ * dy⁻¹ ^ 2) * u (p.1, p.2.1 - 1, p.2.2) +
        (dt * (√S)⁻¹ * dz⁻¹ ^ 2) * u (p.1, p.2.1, p.2.2 - 1) := by
    have hexp : bwdDiffX dx u p / dx + bwdDiffY dy u p / dy + bwdDiffZ dz u p / dz =
        S * u p - (dx⁻¹ ^ 2 * u (p.1 - 1, p.2.1, p.2.2) +
          dy⁻¹ ^ 2 * u (p.1, p.2.1 - 1, p.2.2) + dz⁻¹ ^ 2 * u (p.1, p.2.1, p.2.2 - 1)) := by
      dsimp only [S]; rw [invSqSum_def, bwdDiffX_def, bwdDiffY_def, bwdDiffZ_def]
      simp only [div_eq_mul_inv, inv_pow]; ring
    rw [linearDiagonalUpwindStep_def]
    change u p - dt * ((√S)⁻¹ *
      (bwdDiffX dx u p / dx + bwdDiffY dy u p / dy + bwdDiffZ dz u p / dz)) = _
    rw [hexp, mul_sub, ← mul_assoc (√S)⁻¹ S (u p), hS_div]; ring
  have hw_sum : (1 - dt * √S) + (dt * (√S)⁻¹ * dx⁻¹ ^ 2) + (dt * (√S)⁻¹ * dy⁻¹ ^ 2) +
      (dt * (√S)⁻¹ * dz⁻¹ ^ 2) = 1 := by
    have hsumS : dx⁻¹ ^ 2 + dy⁻¹ ^ 2 + dz⁻¹ ^ 2 = S := rfl
    calc (1 - dt * √S) + (dt * (√S)⁻¹ * dx⁻¹ ^ 2) + (dt * (√S)⁻¹ * dy⁻¹ ^ 2) +
          (dt * (√S)⁻¹ * dz⁻¹ ^ 2)
        = 1 - dt * √S + dt * ((√S)⁻¹ * (dx⁻¹ ^ 2 + dy⁻¹ ^ 2 + dz⁻¹ ^ 2)) := by ring
      _ = 1 := by rw [hsumS, hS_div]; ring
  rw [hconv]
  exact abs_convex4_le (by linarith) (by positivity) (by positivity) (by positivity) hw_sum
    (hu p) (hu _) (hu _) (hu _)

/-- Alternating `±1` checkerboard mode `checkerboard3D (i, j, k) = 1` if `Even (i + j + k)` else
`-1`. -/
noncomputable def checkerboard3D : ℤ × ℤ × ℤ → ℝ :=
  fun (i, j, k) ↦ if Even (i + j + k) then 1 else -1
lemma checkerboard3D_def (i j k : ℤ) :
    checkerboard3D (i, j, k) = if Even (i + j + k) then 1 else -1 := rfl
/-- Pointwise unit magnitude `|checkerboard3D q| = 1` at every lattice point `q`. -/
@[simp, grind =] theorem abs_checkerboard3D (q : ℤ × ℤ × ℤ) : |checkerboard3D q| = 1 := by
  rcases q with ⟨i, j, k⟩
  by_cases h : Even (i + j + k) <;> simp [checkerboard3D_def, h]

/-- `checkerboard3D` has unit `ℓ^∞` bound `|checkerboard3D q| ≤ 1` at every lattice point `q`. -/
theorem abs_checkerboard3D_le_one (q : ℤ × ℤ × ℤ) : |checkerboard3D q| ≤ 1 := by
  rw [abs_checkerboard3D]

/-- At `(0, 0, 0)` with `dt = 3 / 5, dx = dy = dz = 1`, `linearDiagonalUpwindStep` maps
`checkerboard3D` to `1 - (6 / 5) * √3`. -/
theorem linearDiagonalUpwindStep_checkerboard3D_eq :
    linearDiagonalUpwindStep (3 / 5) 1 1 1 checkerboard3D (0, 0, 0) = 1 - (6 / 5) * √3 := by
  have hodd_neg1 : ¬ Even ((-1 : ℤ)) := by rintro ⟨m, hm⟩; omega
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hinv3 : (√3 : ℝ)⁻¹ * 6 = 2 * √3 := by
    apply mul_left_cancel₀ hsqrt3_pos.ne'
    have h3 : (√3 : ℝ) * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc √3 * ((√3)⁻¹ * 6) = (√3 * (√3)⁻¹) * 6 := by ring
      _ = 6 := by rw [mul_inv_cancel₀ hsqrt3_pos.ne', one_mul]
      _ = √3 * (2 * √3) := by nlinarith [h3]
  rw [linearDiagonalUpwindStep_def, invSqSum_def, bwdDiffX_def, bwdDiffY_def, bwdDiffZ_def]
  simp only [zero_sub, checkerboard3D_def, zero_add, add_zero, Even.zero, ↓reduceIte, hodd_neg1]
  norm_num [show (1 : ℝ)⁻¹ ^ 2 + 1⁻¹ ^ 2 + 1⁻¹ ^ 2 = 3 by norm_num]
  nlinarith [hinv3]

/-- At `(0, 0, 0)` with `dt = 3 / 5, dx = dy = dz = 1`,
`1 < |linearDiagonalUpwindStep (3 / 5) 1 1 1 checkerboard3D (0, 0, 0)|`. -/
theorem one_lt_abs_linearDiagonalUpwindStep_checkerboard3D :
    1 < |linearDiagonalUpwindStep (3 / 5) 1 1 1 checkerboard3D (0, 0, 0)| := by
  rw [linearDiagonalUpwindStep_checkerboard3D_eq]
  have hsq : (2 : ℝ) ^ 2 < ((6 / 5 : ℝ) * √3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hgt2 : 2 < (6 / 5 : ℝ) * √3 := by
    nlinarith [show (0 : ℝ) ≤ (6 / 5 : ℝ) * √3 by positivity]
  rw [abs_of_neg (by linarith)]; linarith

/-- Disproof of `ℓ^∞`-contractivity of `linearDiagonalUpwindStep` under `satisfiesPaperCFL`. -/
theorem not_linearDiagonalUpwindStep_contractive_of_satisfiesPaperCFL :
    ¬ ∀ (dt dx dy dz : ℝ) (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ),
        satisfiesPaperCFL dt 1 0 dx dy dz →
        (∀ q, |u q| ≤ 1) →
        |linearDiagonalUpwindStep dt dx dy dz u p| ≤ 1 := by
  intro hall
  exact not_lt_of_ge
    (hall (3 / 5) 1 1 1 checkerboard3D (0, 0, 0)
      satisfiesPaperCFL_three_fifths abs_checkerboard3D_le_one)
    one_lt_abs_linearDiagonalUpwindStep_checkerboard3D

/-! ### 5. Inviscid step-size limitation, 1D specialization, and shallow CFL witness -/

/-- Exact characterization of when the inviscid CFL step size `cflStepSizeInviscid C vMax dx dy dz`
satisfies the full viscous paper CFL condition `satisfiesPaperCFL`. -/
theorem satisfiesPaperCFL_cflStepSizeInviscid_iff {C vMax α dx dy dz : ℝ}
    (hC : 0 ≤ C) (hv : 0 < vMax) (hα : 0 ≤ α) (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz) :
    satisfiesPaperCFL (cflStepSizeInviscid C vMax dx dy dz) vMax α dx dy dz ↔
      C * (1 + (min dx (min dy dz) / vMax) * (2 * α * invSqSum dx dy dz)) < 1 := by
  have hmin : 0 < min dx (min dy dz) := lt_min hdx (lt_min hdy hdz)
  have hdt : 0 ≤ cflStepSizeInviscid C vMax dx dy dz := by
    rw [cflStepSizeInviscid_def]; positivity
  have hprod : cflStepSizeInviscid C vMax dx dy dz * paperCflDenominator vMax α dx dy dz =
      C * (1 + (min dx (min dy dz) / vMax) * (2 * α * invSqSum dx dy dz)) := by
    rw [cflStepSizeInviscid_def, paperCflDenominator_def, invSqSum_def]
    field_simp [hv.ne', hmin.ne', hdx.ne', hdy.ne', hdz.ne']
    ring
  rw [satisfiesPaperCFL_iff, hprod]
  exact ⟨fun h ↦ h.2.2.2.2.2.2, fun h ↦ ⟨hdx, hdy, hdz, hdt, hv.le, hα, h⟩⟩

/-- Disproof of the inviscid step-size simplification under `\alpha / \min h \ll \max|V_n|`:
even with `\alpha / \min\{\Delta x,\Delta y,\Delta z\} = |V_n| / 101 < |V_n| / 100` on the shallow
mesh spacing `1 / 40` and `C = 99 / 100 \in (0, 1)`, `cflStepSizeInviscid` violates
`satisfiesPaperCFL`. -/
theorem not_satisfiesPaperCFL_cflStepSizeInviscid_shallow :
    ¬ ∀ (C vMax α dx dy dz : ℝ),
        0 < C → C < 1 → 0 < vMax → 0 ≤ α → 0 < dx → 0 < dy → 0 < dz →
        α / min dx (min dy dz) < vMax / 100 →
        satisfiesPaperCFL (cflStepSizeInviscid C vMax dx dy dz) vMax α dx dy dz := by
  intro hall
  have hcfl := hall (99 / 100) 1 (1 / 4040) (1 / 40) (1 / 40) (1 / 40)
    (by norm_num) (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [satisfiesPaperCFL_cflStepSizeInviscid_iff (by norm_num) one_pos (by norm_num)
    (by norm_num) (by norm_num) (by norm_num), invSqSum_def] at hcfl
  norm_num at hcfl

private lemma hjGodunovStep_nonneg_axisX {v α dt dx dy dz : ℝ}
    (hcfl : satisfiesPaperCFL dt |v| α dx dy dz) {w : ℤ × ℤ × ℤ → ℝ} {p : ℤ × ℤ × ℤ}
    (hw : ∀ q ∈ stencil3D p, 0 ≤ w q)
    (hy_const : w (p.1, p.2.1 + 1, p.2.2) = w p ∧ w (p.1, p.2.1 - 1, p.2.2) = w p)
    (hz_const : w (p.1, p.2.1, p.2.2 + 1) = w p ∧ w (p.1, p.2.1, p.2.2 - 1) = w p) :
    0 ≤ hjGodunovStep v α dt dx dy dz w p := by
  obtain ⟨hdx, hdy, hdz, hdt, -, hα, hbound⟩ := hcfl
  have hmin_pos : 0 < min dx (min dy dz) := lt_min hdx (lt_min hdy hdz)
  have hw0 : 0 ≤ w p := hw p (by simp)
  have hwp : 0 ≤ w (p.1 + 1, p.2.1, p.2.2) := hw _ (by simp)
  have hwm : 0 ≤ w (p.1 - 1, p.2.1, p.2.2) := hw _ (by simp)
  have hlap_eq : discreteLaplacian3D dx dy dz w p =
      (w (p.1 + 1, p.2.1, p.2.2) - 2 * w p + w (p.1 - 1, p.2.1, p.2.2)) / dx ^ 2 := by
    rw [discreteLaplacian3D_def, hy_const.1, hy_const.2, hz_const.1, hz_const.2]; ring
  have hlap_ge : -(w p * (2 * dx⁻¹ ^ 2)) ≤ discreteLaplacian3D dx dy dz w p := by
    rw [hlap_eq]
    have hpos : 0 ≤ (w (p.1 + 1, p.2.1, p.2.2) + w (p.1 - 1, p.2.1, p.2.2)) * dx⁻¹ ^ 2 := by
      positivity
    have hsplit :
        (w (p.1 + 1, p.2.1, p.2.2) - 2 * w p + w (p.1 - 1, p.2.1, p.2.2)) / dx ^ 2 =
          -(w p * (2 * dx⁻¹ ^ 2)) +
            (w (p.1 + 1, p.2.1, p.2.2) + w (p.1 - 1, p.2.1, p.2.2)) * dx⁻¹ ^ 2 := by
      rw [div_eq_mul_inv, ← inv_pow]; ring
    linarith
  have hvisc_1d : dt * (α * (2 * dx⁻¹ ^ 2)) ≤ 1 := by
    rw [paperCflDenominator_def] at hbound
    have hrem : 0 ≤ |v| / min dx (min dy dz) + 2 * α / dy ^ 2 + 2 * α / dz ^ 2 := by positivity
    have hle : α * (2 * dx⁻¹ ^ 2) ≤ paperCflDenominator |v| α dx dy dz := by
      rw [paperCflDenominator_def, show α * (2 * dx⁻¹ ^ 2) = 2 * α / dx ^ 2 by
        rw [div_eq_mul_inv, ← inv_pow]; ring]
      linarith
    exact (mul_le_mul_of_nonneg_left hle hdt).trans hbound.le
  rcases le_or_gt v 0 with hv | hv
  · have hadv : 0 ≤ -v * godunovUpwindNorm v dx dy dz w p :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hlhs := calc
      w p + dt * (-v * godunovUpwindNorm v dx dy dz w p +
          α * discreteLaplacian3D dx dy dz w p)
        ≥ w p + dt * (0 + α * -(w p * (2 * dx⁻¹ ^ 2))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (add_le_add hadv (mul_le_mul_of_nonneg_left hlap_ge hα)) hdt)
      _ = (1 - dt * (α * (2 * dx⁻¹ ^ 2))) * w p := by ring
      _ ≥ 0 := mul_nonneg (by linarith) hw0
    rwa [hjGodunovStep_def]
  · have hbdy : bwdDiffY dy w p = 0 := by rw [bwdDiffY_def, hy_const.2, sub_self, zero_div]
    have hfdy : fwdDiffY dy w p = 0 := by rw [fwdDiffY_def, hy_const.1, sub_self, zero_div]
    have hbdz : bwdDiffZ dz w p = 0 := by rw [bwdDiffZ_def, hz_const.2, sub_self, zero_div]
    have hfdz : fwdDiffZ dz w p = 0 := by rw [fwdDiffZ_def, hz_const.1, sub_self, zero_div]
    have hg := godunovAxisSq_le_of_nonneg hv.le hdx hw0 hwm hwp
    have hgn_le : godunovUpwindNorm v dx dy dz w p ≤ w p * dx⁻¹ := by
      rw [godunovUpwindNorm_def, hbdy, hfdy, hbdz, hfdz, godunovAxisSq_zero_zero,
        add_zero, add_zero, bwdDiffX_def, fwdDiffX_def]
      refine (Real.sqrt_le_sqrt (y := (w p * dx⁻¹) ^ 2) (hg.trans_eq (by ring))).trans_eq ?_
      exact Real.sqrt_sq (by positivity)
    have hcfl_1d : dt * (v * dx⁻¹ + α * (2 * dx⁻¹ ^ 2)) ≤ 1 := by
      rw [paperCflDenominator_def, abs_of_pos hv] at hbound
      have hdiv : v * dx⁻¹ ≤ v / min dx (min dy dz) := by
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left hv.le hmin_pos (min_le_left dx (min dy dz))
      have hrem : 0 ≤ 2 * α / dy ^ 2 + 2 * α / dz ^ 2 := by positivity
      have hsum : v * dx⁻¹ + α * (2 * dx⁻¹ ^ 2) ≤
          v / min dx (min dy dz) + 2 * α / dx ^ 2 + 2 * α / dy ^ 2 + 2 * α / dz ^ 2 := by
        rw [show α * (2 * dx⁻¹ ^ 2) = 2 * α / dx ^ 2 by rw [div_eq_mul_inv, ← inv_pow]; ring]
        linarith
      exact (mul_le_mul_of_nonneg_left hsum hdt).trans hbound.le
    have hprod_le : -v * (w p * dx⁻¹) ≤ -v * godunovUpwindNorm v dx dy dz w p := by
      have := mul_le_mul_of_nonneg_left hgn_le hv.le; linarith
    have hlhs := calc
      w p + dt * (-v * godunovUpwindNorm v dx dy dz w p +
          α * discreteLaplacian3D dx dy dz w p)
        ≥ w p + dt * (-v * (w p * dx⁻¹) + α * -(w p * (2 * dx⁻¹ ^ 2))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (add_le_add hprod_le (mul_le_mul_of_nonneg_left hlap_ge hα)) hdt)
      _ = (1 - dt * (v * dx⁻¹ + α * (2 * dx⁻¹ ^ 2))) * w p := by ring
      _ ≥ 0 := mul_nonneg (by linarith) hw0
    rwa [hjGodunovStep_def]

/-- Sharp 1D axial specialization: when `u` is constant along the `y` and `z` stencil neighbors
of `p`, the paper's `min{dx, dy, dz}` CFL condition `satisfiesPaperCFL` suffices for the discrete
min-max principle of `hjGodunovStep`. -/
theorem hjGodunovStep_mem_Icc_axisX {v α dt dx dy dz : ℝ}
    (hcfl : satisfiesPaperCFL dt |v| α dx dy dz)
    {u : ℤ × ℤ × ℤ → ℝ} {p : ℤ × ℤ × ℤ} {m M : ℝ}
    (hu : ∀ q ∈ stencil3D p, u q ∈ Set.Icc m M)
    (hy_const : u (p.1, p.2.1 + 1, p.2.2) = u p ∧ u (p.1, p.2.1 - 1, p.2.2) = u p)
    (hz_const : u (p.1, p.2.1, p.2.2 + 1) = u p ∧ u (p.1, p.2.1, p.2.2 - 1) = u p) :
    hjGodunovStep v α dt dx dy dz u p ∈ Set.Icc m M := by
  constructor
  · have hlow := hjGodunovStep_nonneg_axisX hcfl (w := fun q ↦ u q - m)
      (fun q hq ↦ sub_nonneg.mpr (hu q hq).1)
      ⟨by rw [hy_const.1], by rw [hy_const.2]⟩
      ⟨by rw [hz_const.1], by rw [hz_const.2]⟩
    rw [hjGodunovStep_sub_const] at hlow; linarith
  · have hcfl_neg : satisfiesPaperCFL dt |-v| α dx dy dz := by rwa [abs_neg]
    have hupp := hjGodunovStep_nonneg_axisX hcfl_neg (w := fun q ↦ -u q - (-M))
      (fun q hq ↦ by linarith [(hu q hq).2])
      ⟨by rw [hy_const.1], by rw [hy_const.2]⟩
      ⟨by rw [hz_const.1], by rw [hz_const.2]⟩
    rw [hjGodunovStep_sub_const, hjGodunovStep_neg] at hupp; linarith

/-- **Joint shallow-survey CFL witness.** In the shallow benchmark (`B0 = 59500`, `κ₀ = 0.05`,
vertical inducing field, spherical anomaly `shallowAnomalyBall`, surface sensor
`shallowSensorPoint`, grid spacing `1 / 40`, and `α = 1e-4`), the tubular signed-distance `φ` and
normal velocity `vₙ` at `shallowAnomalyCenter` satisfy `0 < vₙ`, both `satisfiesEuclideanCFL` and
`satisfiesPaperCFL` hold for `dt = (1 / 2) * (euclideanCflDenominator |vₙ| 1e-4 ...)⁻¹`, and every
7-point stencil in `[m, M]` stays in `[m, M]` under `hjGodunovStep`. -/
theorem shallowNormalVelocity_cfl_witness :
    let b0Hat : EuclideanSpace ℝ (Fin 3) := inducingDir (Real.pi / 2) 0
    let B := magneticField 59500 b0Hat shallowSurveyDomain
      (piecewiseSusceptibility 0.05 shallowAnomalyBall)
    let φ := signedDistAnomaly shallowAnomalyBall
    let vₙ := normalVelocity 59500 b0Hat 0.05 φ (1 / 5) B (fun _ ↦ 0)
      (fun _ ↦ shallowSensorPoint) (Finset.univ : Finset (Fin 1)) shallowAnomalyCenter
    let dt := (1 / 2 : ℝ) * (euclideanCflDenominator |vₙ| (1 / 10000) (1 / 40) (1 / 40) (1 / 40))⁻¹
    0 < vₙ ∧
      satisfiesEuclideanCFL dt |vₙ| (1 / 10000) (1 / 40) (1 / 40) (1 / 40) ∧
      satisfiesPaperCFL dt |vₙ| (1 / 10000) (1 / 40) (1 / 40) (1 / 40) ∧
      ∀ (u : ℤ × ℤ × ℤ → ℝ) (p : ℤ × ℤ × ℤ) (m M : ℝ),
        (∀ q ∈ stencil3D p, u q ∈ Set.Icc m M) →
        hjGodunovStep vₙ (1 / 10000) dt (1 / 40) (1 / 40) (1 / 40) u p ∈ Set.Icc m M := by
  intro b0Hat B φ vₙ dt
  let qFront : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2 + 1 / 10, 1 / 2, -1 / 4]
  have hq_dist : dist qFront shallowAnomalyCenter = 1 / 10 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    change √(|qFront 0 - shallowAnomalyCenter 0| ^ 2 + |qFront 1 - shallowAnomalyCenter 1| ^ 2 +
      |qFront 2 - shallowAnomalyCenter 2| ^ 2) = 1 / 10
    have h0 : qFront 0 - shallowAnomalyCenter 0 = 1 / 10 := by
      change (1 / 2 + 1 / 10 : ℝ) - 1 / 2 = 1 / 10; ring
    have h1 : qFront 1 - shallowAnomalyCenter 1 = 0 := by change (1 / 2 : ℝ) - 1 / 2 = 0; ring
    have h2 : qFront 2 - shallowAnomalyCenter 2 = 0 := by change (-1 / 4 : ℝ) - (-1 / 4) = 0; ring
    have hsq : |qFront 0 - shallowAnomalyCenter 0| ^ 2 + |qFront 1 - shallowAnomalyCenter 1| ^ 2 +
        |qFront 2 - shallowAnomalyCenter 2| ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [h0, h1, h2]; norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hq_front : qFront ∈ frontier shallowAnomalyBall := by
    rw [shallowAnomalyBall_def, frontier, closure_ball shallowAnomalyCenter (by norm_num),
      Metric.isOpen_ball.interior_eq]
    refine ⟨?_, ?_⟩
    · simp [Metric.mem_closedBall, hq_dist]
    · simp [Metric.mem_ball, hq_dist]
  have hφ_abs : |φ shallowAnomalyCenter| < 1 / 5 := by
    have hmem : shallowAnomalyCenter ∈ shallowAnomalyBall :=
      Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10)
    have hval : φ shallowAnomalyCenter =
        Metric.infDist shallowAnomalyCenter (frontier shallowAnomalyBall) :=
      signedDistAnomaly_of_mem hmem
    have hle : φ shallowAnomalyCenter ≤ 1 / 10 := by
      rw [hval]
      exact (Metric.infDist_le_dist_of_mem hq_front).trans_eq (by rw [dist_comm, hq_dist])
    have hnonneg : 0 ≤ φ shallowAnomalyCenter := by rw [hval]; exact Metric.infDist_nonneg
    rw [abs_of_nonneg hnonneg]; linarith
  have hB2_neg : B shallowSensorPoint 2 < 0 := by
    rw [magneticField_apply_eq_magneticComponent 59500 b0Hat 2
      integrableOn_shallowSurveyDomain_piecewiseSusceptibility]
    exact magneticComponent_shallowSurveyDomain_two_neg
  have hd_pos : 0 < magneticModulus (B shallowSensorPoint) :=
    magneticModulus_shallowSurveyDomain_pos
  have hK0 : magneticKernel b0Hat shallowSensorPoint shallowAnomalyCenter 0 = 0 := by
    rw [magneticKernel_def]; dsimp only [b0Hat]; rw [inducingDir_pi_div_two_zero]
    change _ * ((_ / _) * (shallowSensorPoint 0 - shallowAnomalyCenter 0) -
      (-(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0)) = 0
    simp [shallowSensorPoint_apply_zero, shallowAnomalyCenter_apply_zero]
  have hK1 : magneticKernel b0Hat shallowSensorPoint shallowAnomalyCenter 1 = 0 := by
    rw [magneticKernel_def]; dsimp only [b0Hat]; rw [inducingDir_pi_div_two_zero]
    change _ * ((_ / _) * (shallowSensorPoint 1 - shallowAnomalyCenter 1) -
      (-(EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 1)) = 0
    simp [shallowSensorPoint_apply_one, shallowAnomalyCenter_apply_one]
  have hK2 : magneticKernel b0Hat shallowSensorPoint shallowAnomalyCenter 2 < 0 :=
    magneticKernel_shallowAnomalyBall_two_neg shallowAnomalyCenter
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 10))
  have hv_pos : 0 < vₙ := by
    dsimp only [vₙ]
    rw [normalVelocity_of_abs_lt _ _ _ _ _ _ _ hφ_abs, Fin.sum_univ_three]
    simp only [Fin.sum_univ_one, hK0, hK1, mul_zero, Finset.card_univ, Fintype.card_fin]
    have hlead : 0 < ((59500 * 0.05 : ℝ) / (4 * Real.pi * ↑(1 : ℕ))) := by positivity
    have hprod : 0 <
        (B shallowSensorPoint 2 / magneticModulus (B shallowSensorPoint)) *
          (magneticModulus (B shallowSensorPoint) - 0) *
          magneticKernel b0Hat shallowSensorPoint shallowAnomalyCenter 2 := by
      have hterm :
          (B shallowSensorPoint 2 / magneticModulus (B shallowSensorPoint)) *
            (magneticModulus (B shallowSensorPoint) - 0) = B shallowSensorPoint 2 := by
        rw [sub_zero]; exact div_mul_cancel₀ _ hd_pos.ne'
      rw [hterm]
      exact mul_pos_of_neg_of_neg hB2_neg hK2
    linarith [mul_pos hlead hprod, show
      (B shallowSensorPoint 0 / magneticModulus (B shallowSensorPoint)) *
        (magneticModulus (B shallowSensorPoint) - 0) * 0 = (0 : ℝ) by ring]
  have hD_pos : 0 < euclideanCflDenominator |vₙ| (1 / 10000) (1 / 40) (1 / 40) (1 / 40) :=
    euclideanCflDenominator_pos (abs_nonneg vₙ) (by norm_num) (Or.inl (abs_pos.mpr hv_pos.ne'))
      (by norm_num)
  have hcflE : satisfiesEuclideanCFL dt |vₙ| (1 / 10000) (1 / 40) (1 / 40) (1 / 40) := by
    rw [satisfiesEuclideanCFL_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by dsimp only [dt]; positivity,
      abs_nonneg vₙ, by norm_num, ?_⟩
    dsimp only [dt]
    rw [mul_assoc, inv_mul_cancel₀ hD_pos.ne', mul_one]
    norm_num
  have hdt_pos : 0 < dt := by dsimp only [dt]; positivity
  have hcflP : satisfiesPaperCFL dt |vₙ| (1 / 10000) (1 / 40) (1 / 40) (1 / 40) :=
    satisfiesPaperCFL_of_satisfiesEuclideanCFL_of_pos hcflE hdt_pos (abs_pos.mpr hv_pos.ne')
  exact ⟨hv_pos, hcflE, hcflP, fun u p m M hu ↦ hjGodunovStep_mem_Icc hcflE hu⟩

end Papers.arxiv_2201_03964
