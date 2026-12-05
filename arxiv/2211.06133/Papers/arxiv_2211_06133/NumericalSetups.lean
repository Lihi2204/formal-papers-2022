module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, "Local-basis Difference
   Potentials Method for elliptic PDEs in complex geometry", arXiv:2211.06133 (v1),
   https://arxiv.org/abs/2211.06133, DOI: https://doi.org/10.1016/j.jcp.2023.112246. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06133.Defs
public import Papers.arxiv_2211_06133.LocalBasis

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 2D Manufactured Solution and Complex Level-Set Geometries

Formalizes the two-dimensional PDE test problem, Robin boundary condition operator, and implicit
level-set benchmark geometries from Section 4 of Qing Xia, *Local-basis Difference Potentials
Method for elliptic PDEs in complex geometry* (`arXiv:2211.06133v1`,
`tex/numerics.tex`), under standard Lean axioms.

## Main declarations

- **Manufactured solution and elliptic PDE**:
  `Papers.arxiv_2211_06133.manufacturedSol`,
  `Papers.arxiv_2211_06133.contDiff_manufacturedSol`,
  `Papers.arxiv_2211_06133.fderiv_manufacturedSol_apply`,
  `Papers.arxiv_2211_06133.laplacian_manufacturedSol`,
  `Papers.arxiv_2211_06133.helmholtz_manufacturedSol`.
- **Elliptical domain and Robin boundary condition**:
  `Papers.arxiv_2211_06133.ellipseDomain`,
  `Papers.arxiv_2211_06133.mem_ellipseDomain_interior`,
  `Papers.arxiv_2211_06133.mem_ellipseDomain_boundary`,
  `Papers.arxiv_2211_06133.ellipseDomain_psi_neg_x_pos_y`,
  `Papers.arxiv_2211_06133.ellipseDomain_psi_neg_x_neg_y`,
  `Papers.arxiv_2211_06133.ellipseDomain_interior_subset_auxBox`,
  `Papers.arxiv_2211_06133.ellipseDomain_boundary_subset_auxBox`,
  `Papers.arxiv_2211_06133.robinBoundaryResidual`,
  `Papers.arxiv_2211_06133.robinBoundaryResidual_eq_zero_iff`,
  `Papers.arxiv_2211_06133.ellipseOutwardNormal`,
  `Papers.arxiv_2211_06133.norm_ellipseOutwardNormal_eq_one`,
  `Papers.arxiv_2211_06133.fderiv_ellipseDomain_psi_outwardNormal_pos`.
- **Multi-connected domain**:
  `Papers.arxiv_2211_06133.multiPsi1`, `Papers.arxiv_2211_06133.multiPsi2`,
  `Papers.arxiv_2211_06133.multiPsi3`, `Papers.arxiv_2211_06133.multiConnectedDomain`,
  `Papers.arxiv_2211_06133.disjoint_multiPsi2_multiPsi3_holes`,
  `Papers.arxiv_2211_06133.multiPsi2_hole_subset_outerDisk`,
  `Papers.arxiv_2211_06133.multiPsi3_hole_subset_outerDisk`,
  `Papers.arxiv_2211_06133.mem_multiConnectedDomain_interior`,
  `Papers.arxiv_2211_06133.multiConnectedDomain_interior_subset_auxBox`.
- **Triangular domain with corners**:
  `Papers.arxiv_2211_06133.triangleV1`, `Papers.arxiv_2211_06133.triangleV2`,
  `Papers.arxiv_2211_06133.triangleV3`, `Papers.arxiv_2211_06133.triangleDetMatrix`,
  `Papers.arxiv_2211_06133.triangleDelta`, `Papers.arxiv_2211_06133.triangleDelta_eq`,
  `Papers.arxiv_2211_06133.triangleDelta_ne_zero`,
  `Papers.arxiv_2211_06133.trianglePsi1`, `Papers.arxiv_2211_06133.trianglePsi2`,
  `Papers.arxiv_2211_06133.triangleDomain`,
  `Papers.arxiv_2211_06133.triangle_barycentric_kronecker`,
  `Papers.arxiv_2211_06133.triangle_barycentric_combination`,
  `Papers.arxiv_2211_06133.mem_triangleDomain_interior`,
  `Papers.arxiv_2211_06133.triangleDomain_interior_subset_auxBox`.

## Source correspondence (`tex/numerics.tex`, `arXiv:2211.06133v1`)

- Lines 2–6 (manufactured solution `u(x, y) = sin(x) cos(y)` and PDE `Δu - σ u = f`):
  `manufacturedSol`, `contDiff_manufacturedSol`, `laplacian_manufacturedSol`,
  `helmholtz_manufacturedSol`.
- Lines 9–34 (elliptical level-set geometry `ψ(x, y) = x^2 + α^2 y^2 - 1` inside
  `[-1.2, 1.2] × [-1.2, 1.2]`): `ellipseDomain`, `mem_ellipseDomain_interior`,
  `mem_ellipseDomain_boundary`, `ellipseDomain_psi_neg_x_pos_y`,
  `ellipseDomain_psi_neg_x_neg_y`, `ellipseDomain_interior_subset_auxBox`.
- Lines 115–121 (Robin boundary condition `∂u / ∂n + u = g`): `robinBoundaryResidual`,
  `ellipseOutwardNormal`, `norm_ellipseOutwardNormal_eq_one`,
  `robinBoundaryResidual_manufacturedSol`.
- Lines 153–175 (perforated unit disk `ψ = ψ₁ ψ₂ ψ₃` inside `[-1.15, 1.15] × [-1.15, 1.15]`):
  `multiPsi1`, `multiPsi2`, `multiPsi3`, `multiConnectedDomain`,
  `disjoint_multiPsi2_multiPsi3_holes`, `multiPsi2_hole_subset_outerDisk`,
  `multiPsi3_hole_subset_outerDisk`, `mem_multiConnectedDomain_interior`,
  `multiConnectedDomain_interior_subset_auxBox`.
- Lines 252–290 (triangular level-set geometry `ψ = -min(ψ₁, ψ₂, 1 - ψ₁ - ψ₂)` inside
  `[-1.1, 1.1] × [-1.1, 1.1]`): `triangleV1`, `triangleV2`, `triangleV3`, `triangleDetMatrix`,
  `triangleDelta`, `trianglePsi1`, `trianglePsi2`, `triangleDomain`,
  `triangle_barycentric_kronecker`, `mem_triangleDomain_interior`,
  `triangleDomain_interior_subset_auxBox`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_06133

/-! ### Two-Dimensional Euclidean Point Constructor -/

/-- Point `(x, y)` in the two-dimensional Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def point2D (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

theorem point2D_def (x y : ℝ) : point2D x y = WithLp.toLp 2 ![x, y] := by rfl

@[simp, grind =]
theorem point2D_zero (x y : ℝ) : point2D x y 0 = x := by rfl

@[simp, grind =]
theorem point2D_one (x y : ℝ) : point2D x y 1 = y := by rfl

@[simp, grind =]
theorem point2D_eta (p : EuclideanSpace ℝ (Fin 2)) : point2D (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> rfl

/-- Compatibility between `gridPoint2D` and `point2D`. -/
theorem gridPoint2D_eq_point2D (x₀ y₀ h : ℝ) (j k : ℤ) :
    gridPoint2D x₀ y₀ h j k = point2D (x₀ + (j : ℝ) * h) (y₀ + (k : ℝ) * h) := by
  ext i
  fin_cases i <;> simp

/-! ### 1. Manufactured Solution and Modified Helmholtz PDE -/

/-- Two-dimensional manufactured solution `u(x, y) = sin(x) * cos(y)` on `ℝ²`. -/
noncomputable def manufacturedSol (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (p 0) * Real.cos (p 1)

theorem manufacturedSol_def :
    manufacturedSol = fun p : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (p 0) * Real.cos (p 1) := by
  rfl

@[simp, grind =]
theorem manufacturedSol_apply (p : EuclideanSpace ℝ (Fin 2)) :
    manufacturedSol p = Real.sin (p 0) * Real.cos (p 1) := by rfl

/-- Real-analytic (`ContDiff ℝ ⊤`) regularity of `manufacturedSol` on `ℝ²`. -/
theorem contDiff_manufacturedSol : ContDiff ℝ ⊤ manufacturedSol := by
  rw [manufacturedSol_def]
  exact (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).mul
    (Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

private lemma hasFDerivAt_manufacturedSol (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt manufacturedSol
      (Real.sin (p 0) • ((-Real.sin (p 1)) • (EuclideanSpace.proj (𝕜 := ℝ) 1 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) +
        Real.cos (p 1) • (Real.cos (p 0) • (EuclideanSpace.proj (𝕜 := ℝ) 0 :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) p := by
  rw [manufacturedSol_def]
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsin := (Real.hasDerivAt_sin (p 0)).comp_hasFDerivAt p h0
  have hcos := (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p h1
  exact hsin.mul hcos

/-- Directional Fréchet derivative of `manufacturedSol` at `p` along `v`. -/
theorem fderiv_manufacturedSol_apply (p v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ manufacturedSol p v =
      Real.cos (p 0) * Real.cos (p 1) * v 0 - Real.sin (p 0) * Real.sin (p 1) * v 1 := by
  rw [(hasFDerivAt_manufacturedSol p).fderiv]
  simp only [add_apply, smul_apply, EuclideanSpace.proj, smul_eq_mul]
  change Real.sin (p 0) * (-Real.sin (p 1) * v 1) +
      Real.cos (p 1) * (Real.cos (p 0) * v 0) = _
  ring

/-- Exact Laplacian identity `Δu = -2 u` for `manufacturedSol`. -/
theorem laplacian_manufacturedSol (p : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian manufacturedSol p = -2 * manufacturedSol p := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let proj1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) p,
    Fin.sum_univ_two, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  let L0 : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight proj0
  let L1 : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight proj1
  have hF_eq : fderiv ℝ manufacturedSol =
      fun q : EuclideanSpace ℝ (Fin 2) ↦
        L0 (Real.cos (q 0) * Real.cos (q 1)) + L1 (-Real.sin (q 0) * Real.sin (q 1)) := by
    ext q v
    rw [fderiv_manufacturedSol_apply]
    simp only [L0, L1, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      add_apply, smul_apply, proj0, proj1, EuclideanSpace.proj, smul_eq_mul]
    change _ = Real.cos (q 0) * Real.cos (q 1) * v 0 +
      (-Real.sin (q 0) * Real.sin (q 1)) * v 1
    ring
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) proj0 p := proj0.hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) proj1 p := proj1.hasFDerivAt
  have hc0 := ((Real.hasDerivAt_cos (p 0)).comp_hasFDerivAt p h0).fun_mul
    ((Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p h1)
  have hc1 := ((Real.hasDerivAt_sin (p 0)).neg.comp_hasFDerivAt p h0).fun_mul
    ((Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p h1)
  have hF0 := ((ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) L0).comp p hc0).fun_add
    ((ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) L1).comp p hc1)
  have hF := hF0.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun hF_eq))
  rw [hF.fderiv]
  have hb00 : proj0 (b 0) = 1 := by simp [proj0, b, EuclideanSpace.basisFun_apply]
  have hb01 : proj1 (b 0) = 0 := by simp [proj1, b, EuclideanSpace.basisFun_apply]
  have hb10 : proj0 (b 1) = 0 := by simp [proj0, b, EuclideanSpace.basisFun_apply]
  have hb11 : proj1 (b 1) = 1 := by simp [proj1, b, EuclideanSpace.basisFun_apply]
  simp only [L0, L1, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul,
    Function.comp_apply, Pi.neg_apply, hb00, hb01, hb10, hb11, manufacturedSol_apply]
  ring

/-- Exact modified Helmholtz forcing identity `Δu - σ u = -(2 + σ) u` for `manufacturedSol`. -/
theorem helmholtz_manufacturedSol (σ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian manufacturedSol p - σ * manufacturedSol p =
      -(2 + σ) * manufacturedSol p := by
  rw [laplacian_manufacturedSol]
  ring

/-! ### 2. Elliptical Domain and Robin Boundary Condition -/

/-- Elliptical level-set domain with aspect ratio parameter `α` and defining function
`ψ(x, y) = x^2 + α^2 * y^2 - 1`. -/
noncomputable def ellipseDomain (α : ℝ) : LevelSetDomain (EuclideanSpace ℝ (Fin 2)) where
  psi p := (p 0) ^ 2 + α ^ 2 * (p 1) ^ 2 - 1

theorem ellipseDomain_def (α : ℝ) :
    ellipseDomain α = ⟨fun p ↦ (p 0) ^ 2 + α ^ 2 * (p 1) ^ 2 - 1⟩ := by rfl

@[simp, grind =]
theorem ellipseDomain_psi (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (ellipseDomain α).psi p = (p 0) ^ 2 + α ^ 2 * (p 1) ^ 2 - 1 := by rfl

/-- Characterization of the elliptical domain interior `{p | x^2 + α^2 y^2 < 1}`. -/
theorem mem_ellipseDomain_interior (α : ℝ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (ellipseDomain α).interior ↔ (p 0) ^ 2 + α ^ 2 * (p 1) ^ 2 < 1 := by
  rw [LevelSetDomain.mem_interior, ellipseDomain_psi, sub_lt_zero]

/-- Characterization of the elliptical domain boundary `{p | x^2 + α^2 y^2 = 1}`. -/
theorem mem_ellipseDomain_boundary (α : ℝ) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ (ellipseDomain α).boundary ↔ (p 0) ^ 2 + α ^ 2 * (p 1) ^ 2 = 1 := by
  rw [LevelSetDomain.mem_boundary, ellipseDomain_psi, sub_eq_zero]

/-- The origin lies inside `(ellipseDomain α).interior` for every `α : ℝ`. -/
theorem zero_mem_ellipseDomain_interior (α : ℝ) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ (ellipseDomain α).interior := by
  rw [mem_ellipseDomain_interior]
  simp

/-- The point `(1, 0)` lies on `(ellipseDomain α).boundary` for every `α : ℝ`. -/
theorem point2D_one_zero_mem_ellipseDomain_boundary (α : ℝ) :
    point2D 1 0 ∈ (ellipseDomain α).boundary := by
  rw [mem_ellipseDomain_boundary]
  simp

/-- Reflection symmetry `(-x, y)` of the elliptical level-set function across the `y`-axis. -/
theorem ellipseDomain_psi_neg_x_pos_y (α x y : ℝ) :
    (ellipseDomain α).psi (point2D (-x) y) = (ellipseDomain α).psi (point2D x y) := by
  simp

/-- Central reflection symmetry `(-x, -y)` of the elliptical level-set function. -/
theorem ellipseDomain_psi_neg_x_neg_y (α x y : ℝ) :
    (ellipseDomain α).psi (point2D (-x) (-y)) = (ellipseDomain α).psi (point2D x y) := by
  simp

/-- Reflection symmetry `(x, -y)` of the elliptical level-set function across the `x`-axis. -/
theorem ellipseDomain_psi_pos_x_neg_y (α x y : ℝ) :
    (ellipseDomain α).psi (point2D x (-y)) = (ellipseDomain α).psi (point2D x y) := by
  simp

/-- Antipodal invariance `ψ(-p) = ψ(p)` of `(ellipseDomain α).psi`. -/
theorem ellipseDomain_psi_neg (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (ellipseDomain α).psi (-p) = (ellipseDomain α).psi p := by
  simp

/-- Symmetry of `(ellipseDomain α).interior` under `(x, y) ↦ (-x, y)`. -/
theorem mem_ellipseDomain_interior_neg_x_pos_y (α x y : ℝ) :
    point2D (-x) y ∈ (ellipseDomain α).interior ↔ point2D x y ∈ (ellipseDomain α).interior := by
  simp

/-- Symmetry of `(ellipseDomain α).interior` under `(x, y) ↦ (-x, -y)`. -/
theorem mem_ellipseDomain_interior_neg_x_neg_y (α x y : ℝ) :
    point2D (-x) (-y) ∈ (ellipseDomain α).interior ↔
      point2D x y ∈ (ellipseDomain α).interior := by
  simp

/-- Symmetry of `(ellipseDomain α).boundary` under `(x, y) ↦ (-x, y)`. -/
theorem mem_ellipseDomain_boundary_neg_x_pos_y (α x y : ℝ) :
    point2D (-x) y ∈ (ellipseDomain α).boundary ↔ point2D x y ∈ (ellipseDomain α).boundary := by
  simp

/-- Symmetry of `(ellipseDomain α).boundary` under `(x, y) ↦ (-x, -y)`. -/
theorem mem_ellipseDomain_boundary_neg_x_neg_y (α x y : ℝ) :
    point2D (-x) (-y) ∈ (ellipseDomain α).boundary ↔
      point2D x y ∈ (ellipseDomain α).boundary := by
  simp

private lemma ellipseDomain_psi_nonpos_bounds {α : ℝ} (hα : 1 ≤ α)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : (ellipseDomain α).psi p ≤ 0) :
    p 0 ∈ Set.Icc (-1) 1 ∧ p 1 ∈ Set.Icc (-1) 1 := by
  rw [ellipseDomain_psi] at hp
  have hx2 : (p 0) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (α * p 1)]
  have hα2 : 1 ≤ α ^ 2 := by nlinarith
  have hy_mul : (p 1) ^ 2 ≤ α ^ 2 * (p 1) ^ 2 := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hα2 (sq_nonneg (p 1))
  have hy2 : (p 1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 0)]
  exact ⟨⟨by nlinarith [sq_nonneg (p 0 + 1)], by nlinarith [sq_nonneg (p 0 - 1)]⟩,
    ⟨by nlinarith [sq_nonneg (p 1 + 1)], by nlinarith [sq_nonneg (p 1 - 1)]⟩⟩

/-- For aspect ratio `1 ≤ α`, the elliptical interior `(ellipseDomain α).interior` is contained in
the auxiliary square `[-1.2, 1.2] × [-1.2, 1.2]`. -/
theorem ellipseDomain_interior_subset_auxBox {α : ℝ} (hα : 1 ≤ α) :
    (ellipseDomain α).interior ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1.2) 1.2 ∧ p 1 ∈ Set.Icc (-1.2) 1.2} := by
  intro p hp
  have hb := ellipseDomain_psi_nonpos_bounds hα (LevelSetDomain.mem_interior _ |>.mp hp).le
  exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
    ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩

/-- For aspect ratio `1 ≤ α`, the elliptical boundary `(ellipseDomain α).boundary` is contained in
the auxiliary square `[-1.2, 1.2] × [-1.2, 1.2]`. -/
theorem ellipseDomain_boundary_subset_auxBox {α : ℝ} (hα : 1 ≤ α) :
    (ellipseDomain α).boundary ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1.2) 1.2 ∧ p 1 ∈ Set.Icc (-1.2) 1.2} := by
  intro p hp
  have hb := ellipseDomain_psi_nonpos_bounds hα (LevelSetDomain.mem_boundary _ |>.mp hp).le
  exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
    ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩

/-- Pointwise residual `(∂u / ∂n)(p) + u(p) - g(p)` of the Robin boundary condition
`∂_n u + u = g` along a normal vector field `n` with boundary data `g`. -/
noncomputable def robinBoundaryResidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : E → E) (g u : E → ℝ) (p : E) : ℝ :=
  fderiv ℝ u p (n p) + u p - g p

theorem robinBoundaryResidual_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : E → E) (g u : E → ℝ) :
    robinBoundaryResidual n g u = fun p ↦ fderiv ℝ u p (n p) + u p - g p := by rfl

@[simp, grind =]
theorem robinBoundaryResidual_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : E → E) (g u : E → ℝ) (p : E) :
    robinBoundaryResidual n g u p = fderiv ℝ u p (n p) + u p - g p := by rfl

/-- The Robin boundary residual vanishes at `p` if and only if `∂_n u(p) + u(p) = g(p)`. -/
theorem robinBoundaryResidual_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : E → E) (g u : E → ℝ) (p : E) :
    robinBoundaryResidual n g u p = 0 ↔ fderiv ℝ u p (n p) + u p = g p := by
  rw [robinBoundaryResidual_apply, sub_eq_zero]

/-- Normalized gradient `∇ψ / ‖∇ψ‖` giving the outward unit normal vector field of
`ellipseDomain α`. -/
noncomputable def ellipseOutwardNormal (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ • point2D (p 0) (α ^ 2 * p 1)

theorem ellipseOutwardNormal_def (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    ellipseOutwardNormal α p =
      (Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ • point2D (p 0) (α ^ 2 * p 1) := by rfl

private lemma ellipse_grad_norm_sq_pos {α : ℝ} (hα : α ≠ 0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (ellipseDomain α).boundary) :
    0 < (p 0) ^ 2 + α ^ 4 * (p 1) ^ 2 := by
  rw [mem_ellipseDomain_boundary] at hp
  by_contra hle
  have hα4 : 0 < α ^ 4 := by positivity
  have hx0 : (p 0) ^ 2 = 0 := by
    nlinarith [sq_nonneg (p 0), mul_nonneg hα4.le (sq_nonneg (p 1))]
  have hy0 : α ^ 4 * (p 1) ^ 2 = 0 := by linarith [mul_nonneg hα4.le (sq_nonneg (p 1))]
  have hp1_sq : (p 1) ^ 2 = 0 := (mul_eq_zero.mp hy0).resolve_left hα4.ne'
  rw [hx0, hp1_sq] at hp
  norm_num at hp

/-- For `α ≠ 0`, `ellipseOutwardNormal α p` has unit Euclidean norm at every boundary point `p`
of `ellipseDomain α`. -/
theorem norm_ellipseOutwardNormal_eq_one {α : ℝ} (hα : α ≠ 0) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (ellipseDomain α).boundary) :
    ‖ellipseOutwardNormal α p‖ = 1 := by
  have hpos := ellipse_grad_norm_sq_pos hα hp
  have hsq : ‖ellipseOutwardNormal α p‖ ^ 2 = 1 := by
    rw [ellipseOutwardNormal_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, point2D_zero, point2D_one]
    rw [show ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * p 0) ^ 2 +
        ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * (α ^ 2 * p 1)) ^ 2 =
        ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2)) ^ 2)⁻¹ *
          ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2) by ring,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  nlinarith [norm_nonneg (ellipseOutwardNormal α p), sq_nonneg (‖ellipseOutwardNormal α p‖ - 1)]

/-- Strict outward orientation of `ellipseOutwardNormal α p` along `(ellipseDomain α).boundary`
for `α ≠ 0`: the directional derivative of `(ellipseDomain α).psi` along
`ellipseOutwardNormal α p` is strictly positive. -/
theorem fderiv_ellipseDomain_psi_outwardNormal_pos {α : ℝ} (hα : α ≠ 0)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ (ellipseDomain α).boundary) :
    0 < fderiv ℝ (ellipseDomain α).psi p (ellipseOutwardNormal α p) := by
  have hpos := ellipse_grad_norm_sq_pos hα hp
  have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
      (EuclideanSpace.proj (𝕜 := ℝ) 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
      (EuclideanSpace.proj (𝕜 := ℝ) 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hpsi : HasFDerivAt (ellipseDomain α).psi
      ((p 0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + p 0 • EuclideanSpace.proj (𝕜 := ℝ) 0) +
        (α ^ 2) • (p 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 +
          p 1 • EuclideanSpace.proj (𝕜 := ℝ) 1)) p := by
    have hfun : (ellipseDomain α).psi =
        fun q : EuclideanSpace ℝ (Fin 2) ↦ (q 0 * q 0 + α ^ 2 * (q 1 * q 1)) - 1 := by
      ext q; simp [sq]
    rw [hfun]
    exact ((h0.fun_mul h0).fun_add ((h1.fun_mul h1).const_mul (α ^ 2))).sub_const 1
  rw [hpsi.fderiv, ellipseOutwardNormal_def]
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hp0 : (EuclideanSpace.proj (𝕜 := ℝ) 0)
      ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ • point2D (p 0) (α ^ 2 * p 1)) =
      (Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * p 0 := by
    simp
  have hp1 : (EuclideanSpace.proj (𝕜 := ℝ) 1)
      ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ • point2D (p 0) (α ^ 2 * p 1)) =
      (Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * (α ^ 2 * p 1) := by
    simp
  rw [hp0, hp1]
  have hval : p 0 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * p 0) +
      p 0 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * p 0) +
      α ^ 2 * (p 1 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * (α ^ 2 * p 1)) +
        p 1 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * (α ^ 2 * p 1))) =
      2 * Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2) := by
    have hsqrt : Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    calc p 0 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * p 0) +
          p 0 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * p 0) +
          α ^ 2 * (p 1 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * (α ^ 2 * p 1)) +
            p 1 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ * (α ^ 2 * p 1)))
        = 2 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ *
            ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2)) := by ring
      _ = 2 * ((Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2))⁻¹ *
            (Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2)) ^ 2) := by rw [Real.sq_sqrt hpos.le]
      _ = 2 * Real.sqrt ((p 0) ^ 2 + α ^ 4 * (p 1) ^ 2) := by field_simp [hsqrt]
  rw [hval]
  exact mul_pos two_pos (Real.sqrt_pos.mpr hpos)

/-- Closed-form Robin boundary residual of `manufacturedSol` along any normal field `n`. -/
theorem robinBoundaryResidual_manufacturedSol
    (n : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    robinBoundaryResidual n g manufacturedSol p =
      Real.cos (p 0) * Real.cos (p 1) * (n p 0) -
        Real.sin (p 0) * Real.sin (p 1) * (n p 1) +
        Real.sin (p 0) * Real.cos (p 1) - g p := by
  rw [robinBoundaryResidual_apply, fderiv_manufacturedSol_apply, manufacturedSol_apply]

/-! ### 3. Multi-Connected Domain -/

/-- Outer unit-circle level-set factor `ψ₁(x, y) = x^2 + y^2 - 1`. -/
noncomputable def multiPsi1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (p 0) ^ 2 + (p 1) ^ 2 - 1

theorem multiPsi1_def :
    multiPsi1 = fun p : EuclideanSpace ℝ (Fin 2) ↦ (p 0) ^ 2 + (p 1) ^ 2 - 1 := by rfl

@[simp, grind =]
theorem multiPsi1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    multiPsi1 p = (p 0) ^ 2 + (p 1) ^ 2 - 1 := by rfl

/-- First inner-hole level-set factor `ψ₂(x, y) = 4 * x^2 + 4 * (y - 1 / 2)^2 - 1`
(disk of radius `1 / 2` centered at `(0, 1 / 2)`). -/
noncomputable def multiPsi2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * (p 0) ^ 2 + 4 * (p 1 - 1 / 2) ^ 2 - 1

theorem multiPsi2_def :
    multiPsi2 = fun p : EuclideanSpace ℝ (Fin 2) ↦ 4 * (p 0) ^ 2 + 4 * (p 1 - 1 / 2) ^ 2 - 1 := by
  rfl

@[simp, grind =]
theorem multiPsi2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    multiPsi2 p = 4 * (p 0) ^ 2 + 4 * (p 1 - 1 / 2) ^ 2 - 1 := by rfl

/-- Second inner-hole level-set factor `ψ₃(x, y) = 16 * (x + 3 / 10)^2 + 16 * (y + 2 / 5)^2 - 1`
(disk of radius `1 / 4` centered at `(-3 / 10, -2 / 5)`). -/
noncomputable def multiPsi3 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  16 * (p 0 + 3 / 10) ^ 2 + 16 * (p 1 + 2 / 5) ^ 2 - 1

theorem multiPsi3_def :
    multiPsi3 = fun p : EuclideanSpace ℝ (Fin 2) ↦
      16 * (p 0 + 3 / 10) ^ 2 + 16 * (p 1 + 2 / 5) ^ 2 - 1 := by rfl

@[simp, grind =]
theorem multiPsi3_apply (p : EuclideanSpace ℝ (Fin 2)) :
    multiPsi3 p = 16 * (p 0 + 3 / 10) ^ 2 + 16 * (p 1 + 2 / 5) ^ 2 - 1 := by rfl

/-- Multi-connected perforated-disk domain with product level-set function `ψ = ψ₁ * ψ₂ * ψ₃`. -/
noncomputable def multiConnectedDomain : LevelSetDomain (EuclideanSpace ℝ (Fin 2)) where
  psi p := multiPsi1 p * multiPsi2 p * multiPsi3 p

theorem multiConnectedDomain_def :
    multiConnectedDomain = ⟨fun p ↦ multiPsi1 p * multiPsi2 p * multiPsi3 p⟩ := by rfl

@[simp, grind =]
theorem multiConnectedDomain_psi (p : EuclideanSpace ℝ (Fin 2)) :
    multiConnectedDomain.psi p = multiPsi1 p * multiPsi2 p * multiPsi3 p := by rfl

private lemma multiPsi3_pos_of_multiPsi2_nonpos {p : EuclideanSpace ℝ (Fin 2)}
    (hp2 : multiPsi2 p ≤ 0) : 0 < multiPsi3 p := by
  rw [multiPsi2_apply] at hp2
  rw [multiPsi3_apply]
  have hy_nonneg : 0 ≤ p 1 := by
    by_contra hy
    nlinarith [sq_nonneg (p 0)]
  nlinarith [sq_nonneg (p 0 + 3 / 10)]

/-- The two inner open circular holes `{ψ₂ < 0}` and `{ψ₃ < 0}` are disjoint. -/
theorem disjoint_multiPsi2_multiPsi3_holes :
    Disjoint {p : EuclideanSpace ℝ (Fin 2) | multiPsi2 p < 0}
      {p : EuclideanSpace ℝ (Fin 2) | multiPsi3 p < 0} := by
  rw [Set.disjoint_left]
  intro p hp2 hp3
  change multiPsi2 p < 0 at hp2
  change multiPsi3 p < 0 at hp3
  linarith [multiPsi3_pos_of_multiPsi2_nonpos hp2.le]

/-- Even the closed inner holes `{ψ₂ ≤ 0}` and `{ψ₃ ≤ 0}` are disjoint. -/
theorem disjoint_multiPsi2_multiPsi3_closedHoles :
    Disjoint {p : EuclideanSpace ℝ (Fin 2) | multiPsi2 p ≤ 0}
      {p : EuclideanSpace ℝ (Fin 2) | multiPsi3 p ≤ 0} := by
  rw [Set.disjoint_left]
  intro p hp2 hp3
  change multiPsi2 p ≤ 0 at hp2
  change multiPsi3 p ≤ 0 at hp3
  linarith [multiPsi3_pos_of_multiPsi2_nonpos hp2]

/-- The first inner hole `{ψ₂ < 0}` lies strictly inside the outer unit disk `{ψ₁ < 0}`. -/
theorem multiPsi2_hole_subset_outerDisk :
    {p : EuclideanSpace ℝ (Fin 2) | multiPsi2 p < 0} ⊆
      {p : EuclideanSpace ℝ (Fin 2) | multiPsi1 p < 0} := by
  intro p hp2
  change multiPsi2 p < 0 at hp2
  change multiPsi1 p < 0
  rw [multiPsi2_apply] at hp2
  rw [multiPsi1_apply]
  have hy_lt : p 1 < 1 := by
    by_contra hy
    nlinarith [sq_nonneg (p 0)]
  nlinarith

/-- The second inner hole `{ψ₃ < 0}` lies strictly inside the outer unit disk `{ψ₁ < 0}`. -/
theorem multiPsi3_hole_subset_outerDisk :
    {p : EuclideanSpace ℝ (Fin 2) | multiPsi3 p < 0} ⊆
      {p : EuclideanSpace ℝ (Fin 2) | multiPsi1 p < 0} := by
  intro p hp3
  change multiPsi3 p < 0 at hp3
  change multiPsi1 p < 0
  rw [multiPsi3_apply] at hp3
  rw [multiPsi1_apply]
  nlinarith [sq_nonneg (p 0 + 3 / 5), sq_nonneg (p 1 + 4 / 5)]

/-- Exact sign characterization of `multiConnectedDomain.interior`: a point satisfies
`ψ₁ * ψ₂ * ψ₃ < 0` if and only if it lies inside the outer unit disk (`ψ₁ < 0`) and strictly
outside both inner circular holes (`0 < ψ₂` and `0 < ψ₃`). -/
theorem mem_multiConnectedDomain_interior {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ multiConnectedDomain.interior ↔
      multiPsi1 p < 0 ∧ 0 < multiPsi2 p ∧ 0 < multiPsi3 p := by
  rw [LevelSetDomain.mem_interior, multiConnectedDomain_psi]
  constructor
  · intro hprod
    have h2_pos : 0 < multiPsi2 p := by
      rcases lt_trichotomy (multiPsi2 p) 0 with h2_lt | h2_eq | h2_gt
      · exfalso
        have h1_lt : multiPsi1 p < 0 := multiPsi2_hole_subset_outerDisk h2_lt
        have h3_gt : 0 < multiPsi3 p := multiPsi3_pos_of_multiPsi2_nonpos h2_lt.le
        have h12_pos : 0 < multiPsi1 p * multiPsi2 p := mul_pos_of_neg_of_neg h1_lt h2_lt
        linarith [mul_pos h12_pos h3_gt]
      · exfalso; rw [h2_eq, mul_zero, zero_mul] at hprod; exact lt_irrefl 0 hprod
      · exact h2_gt
    have h3_pos : 0 < multiPsi3 p := by
      rcases lt_trichotomy (multiPsi3 p) 0 with h3_lt | h3_eq | h3_gt
      · exfalso
        have h1_lt : multiPsi1 p < 0 := multiPsi3_hole_subset_outerDisk h3_lt
        have h13_pos : 0 < multiPsi1 p * multiPsi3 p := mul_pos_of_neg_of_neg h1_lt h3_lt
        have hpos : 0 < multiPsi1 p * multiPsi2 p * multiPsi3 p := by
          rw [show multiPsi1 p * multiPsi2 p * multiPsi3 p =
            (multiPsi1 p * multiPsi3 p) * multiPsi2 p by ring]
          exact mul_pos h13_pos h2_pos
        linarith
      · exfalso; rw [h3_eq, mul_zero] at hprod; exact lt_irrefl 0 hprod
      · exact h3_gt
    have h1_neg : multiPsi1 p < 0 := by
      by_contra h1_nonneg
      push Not at h1_nonneg
      have hpos : 0 ≤ multiPsi1 p * multiPsi2 p * multiPsi3 p :=
        mul_nonneg (mul_nonneg h1_nonneg h2_pos.le) h3_pos.le
      linarith
    exact ⟨h1_neg, h2_pos, h3_pos⟩
  · rintro ⟨h1, h2, h3⟩
    have h23 : 0 < multiPsi2 p * multiPsi3 p := mul_pos h2 h3
    rw [mul_assoc]
    exact mul_neg_of_neg_of_pos h1 h23

/-- Boundary decomposition of `multiConnectedDomain`: `p ∈ multiConnectedDomain.boundary` iff `p`
lies on one of the three component circles. -/
theorem mem_multiConnectedDomain_boundary {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ multiConnectedDomain.boundary ↔
      multiPsi1 p = 0 ∨ multiPsi2 p = 0 ∨ multiPsi3 p = 0 := by
  rw [LevelSetDomain.mem_boundary, multiConnectedDomain_psi, mul_eq_zero, mul_eq_zero, or_assoc]

/-- Concrete interior point `(1 / 2, 0) ∈ multiConnectedDomain.interior`. -/
theorem point2D_half_zero_mem_multiConnectedDomain_interior :
    point2D (1 / 2) 0 ∈ multiConnectedDomain.interior := by
  rw [mem_multiConnectedDomain_interior]
  simp only [multiPsi1_apply, multiPsi2_apply, multiPsi3_apply, point2D_zero, point2D_one]
  norm_num

/-- `multiConnectedDomain.interior` is contained in the auxiliary square
`[-1.15, 1.15] × [-1.15, 1.15]`. -/
theorem multiConnectedDomain_interior_subset_auxBox :
    multiConnectedDomain.interior ⊆
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (-1.15) 1.15 ∧ p 1 ∈ Set.Icc (-1.15) 1.15} := by
  intro p hp
  have h1 : (p 0) ^ 2 + (p 1) ^ 2 - 1 < 0 := (mem_multiConnectedDomain_interior.mp hp).1
  have hx : -1 ≤ p 0 ∧ p 0 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 + 1)],
      by nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 - 1)]⟩
  have hy : -1 ≤ p 1 ∧ p 1 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + 1)],
      by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1)]⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `multiConnectedDomain.boundary` is contained in the auxiliary square
`[-1.15, 1.15] × [-1.15, 1.15]`. -/
theorem multiConnectedDomain_boundary_subset_auxBox :
    multiConnectedDomain.boundary ⊆
      {p : EuclideanSpace ℝ (Fin 2) |
        p 0 ∈ Set.Icc (-1.15) 1.15 ∧ p 1 ∈ Set.Icc (-1.15) 1.15} := by
  intro p hp
  have h1 : (p 0) ^ 2 + (p 1) ^ 2 - 1 ≤ 0 := by
    rcases mem_multiConnectedDomain_boundary.mp hp with h | h | h
    · rw [multiPsi1_apply] at h; linarith
    · rw [multiPsi2_apply] at h
      have hy1 : p 1 ≤ 1 := by
        by_contra hy
        nlinarith [sq_nonneg (p 0)]
      nlinarith
    · rw [multiPsi3_apply] at h
      nlinarith [sq_nonneg (p 0 + 3 / 5), sq_nonneg (p 1 + 4 / 5)]
  have hx : -1 ≤ p 0 ∧ p 0 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 + 1)],
      by nlinarith [sq_nonneg (p 1), sq_nonneg (p 0 - 1)]⟩
  have hy : -1 ≤ p 1 ∧ p 1 ≤ 1 :=
    ⟨by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + 1)],
      by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 - 1)]⟩
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 4. Triangular Domain with Corners -/

/-- First vertex `v₁ = (1 / 2, 9 / 10)` of the benchmark triangle. -/
noncomputable def triangleV1 : EuclideanSpace ℝ (Fin 2) := point2D (1 / 2) (9 / 10)

theorem triangleV1_def : triangleV1 = point2D (1 / 2) (9 / 10) := by rfl

@[simp, grind =] theorem triangleV1_zero : triangleV1 0 = 1 / 2 := by rfl
@[simp, grind =] theorem triangleV1_one : triangleV1 1 = 9 / 10 := by rfl

/-- Second vertex `v₂ = (9 / 10, -1 / 5)` of the benchmark triangle. -/
noncomputable def triangleV2 : EuclideanSpace ℝ (Fin 2) := point2D (9 / 10) (-1 / 5)

theorem triangleV2_def : triangleV2 = point2D (9 / 10) (-1 / 5) := by rfl

@[simp, grind =] theorem triangleV2_zero : triangleV2 0 = 9 / 10 := by rfl
@[simp, grind =] theorem triangleV2_one : triangleV2 1 = -1 / 5 := by rfl

/-- Third vertex `v₃ = (-9 / 10, -9 / 10)` of the benchmark triangle. -/
noncomputable def triangleV3 : EuclideanSpace ℝ (Fin 2) := point2D (-9 / 10) (-9 / 10)

theorem triangleV3_def : triangleV3 = point2D (-9 / 10) (-9 / 10) := by rfl

@[simp, grind =] theorem triangleV3_zero : triangleV3 0 = -9 / 10 := by rfl
@[simp, grind =] theorem triangleV3_one : triangleV3 1 = -9 / 10 := by rfl

/-- Homogeneous vertex coordinate matrix `[[1, x₁, y₁], [1, x₂, y₂], [1, x₃, y₃]]` of the
benchmark triangle. -/
noncomputable def triangleDetMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, triangleV1 0, triangleV1 1;
     1, triangleV2 0, triangleV2 1;
     1, triangleV3 0, triangleV3 1]

theorem triangleDetMatrix_def :
    triangleDetMatrix = !![1, triangleV1 0, triangleV1 1;
      1, triangleV2 0, triangleV2 1;
      1, triangleV3 0, triangleV3 1] := by rfl

/-- Signed twice-area determinant `Δ = det triangleDetMatrix` of the benchmark triangle. -/
noncomputable def triangleDelta : ℝ := triangleDetMatrix.det

theorem triangleDelta_def : triangleDelta = triangleDetMatrix.det := by rfl

/-- Exact evaluation `Δ = -113 / 50` of the triangle determinant. -/
theorem triangleDelta_eq : triangleDelta = -113 / 50 := by
  rw [triangleDelta_def, triangleDetMatrix_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.empty_val', Matrix.cons_val_fin_one, triangleV1_zero,
    triangleV1_one, triangleV2_zero, triangleV2_one, triangleV3_zero, triangleV3_one]
  norm_num

/-- Non-vanishing of the triangle determinant `Δ = -113 / 50 ≠ 0`. -/
theorem triangleDelta_ne_zero : triangleDelta ≠ 0 := by
  rw [triangleDelta_eq]
  norm_num

/-- First barycentric coordinate function
`ψ₁(x, y) = ((y₃ - y₁) * (x - x₁) - (x₃ - x₁) * (y - y₁)) / Δ`. -/
noncomputable def trianglePsi1 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((triangleV3 1 - triangleV1 1) * (p 0 - triangleV1 0) -
    (triangleV3 0 - triangleV1 0) * (p 1 - triangleV1 1)) / triangleDelta

theorem trianglePsi1_def :
    trianglePsi1 = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((triangleV3 1 - triangleV1 1) * (p 0 - triangleV1 0) -
        (triangleV3 0 - triangleV1 0) * (p 1 - triangleV1 1)) / triangleDelta := by rfl

@[simp, grind =]
theorem trianglePsi1_apply (p : EuclideanSpace ℝ (Fin 2)) :
    trianglePsi1 p =
      ((triangleV3 1 - triangleV1 1) * (p 0 - triangleV1 0) -
        (triangleV3 0 - triangleV1 0) * (p 1 - triangleV1 1)) / triangleDelta := by rfl

/-- Second barycentric coordinate function
`ψ₂(x, y) = ((x₂ - x₁) * (y - y₁) - (y₂ - y₁) * (x - x₁)) / Δ`. -/
noncomputable def trianglePsi2 (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((triangleV2 0 - triangleV1 0) * (p 1 - triangleV1 1) -
    (triangleV2 1 - triangleV1 1) * (p 0 - triangleV1 0)) / triangleDelta

theorem trianglePsi2_def :
    trianglePsi2 = fun p : EuclideanSpace ℝ (Fin 2) ↦
      ((triangleV2 0 - triangleV1 0) * (p 1 - triangleV1 1) -
        (triangleV2 1 - triangleV1 1) * (p 0 - triangleV1 0)) / triangleDelta := by rfl

@[simp, grind =]
theorem trianglePsi2_apply (p : EuclideanSpace ℝ (Fin 2)) :
    trianglePsi2 p =
      ((triangleV2 0 - triangleV1 0) * (p 1 - triangleV1 1) -
        (triangleV2 1 - triangleV1 1) * (p 0 - triangleV1 0)) / triangleDelta := by rfl

/-- Triangular level-set domain with defining function
`ψ(x, y) = -min (ψ₁(x, y)) (min (ψ₂(x, y)) (1 - ψ₁(x, y) - ψ₂(x, y)))`. -/
noncomputable def triangleDomain : LevelSetDomain (EuclideanSpace ℝ (Fin 2)) where
  psi p := -min (trianglePsi1 p) (min (trianglePsi2 p) (1 - trianglePsi1 p - trianglePsi2 p))

theorem triangleDomain_def :
    triangleDomain = ⟨fun p ↦ -min (trianglePsi1 p)
      (min (trianglePsi2 p) (1 - trianglePsi1 p - trianglePsi2 p))⟩ := by rfl

@[simp, grind =]
theorem triangleDomain_psi (p : EuclideanSpace ℝ (Fin 2)) :
    triangleDomain.psi p =
      -min (trianglePsi1 p) (min (trianglePsi2 p) (1 - trianglePsi1 p - trianglePsi2 p)) := by rfl

/-- Evaluation `ψ₁(v₁) = 0` at the first vertex. -/
theorem trianglePsi1_v1 : trianglePsi1 triangleV1 = 0 := by
  rw [trianglePsi1_apply, triangleDelta_eq]; simp

/-- Evaluation `ψ₂(v₁) = 0` at the first vertex. -/
theorem trianglePsi2_v1 : trianglePsi2 triangleV1 = 0 := by
  rw [trianglePsi2_apply, triangleDelta_eq]; simp

/-- Evaluation `ψ₁(v₂) = 1` at the second vertex. -/
theorem trianglePsi1_v2 : trianglePsi1 triangleV2 = 1 := by
  rw [trianglePsi1_apply, triangleDelta_eq]; simp; norm_num

/-- Evaluation `ψ₂(v₂) = 0` at the second vertex. -/
theorem trianglePsi2_v2 : trianglePsi2 triangleV2 = 0 := by
  rw [trianglePsi2_apply, triangleDelta_eq]; simp; norm_num

/-- Evaluation `ψ₁(v₃) = 0` at the third vertex. -/
theorem trianglePsi1_v3 : trianglePsi1 triangleV3 = 0 := by
  rw [trianglePsi1_apply, triangleDelta_eq]; simp; norm_num

/-- Evaluation `ψ₂(v₃) = 1` at the third vertex. -/
theorem trianglePsi2_v3 : trianglePsi2 triangleV3 = 1 := by
  rw [trianglePsi2_apply, triangleDelta_eq]; simp; norm_num

/-- Kronecker delta property of the three barycentric coordinate functions
`(1 - ψ₁ - ψ₂, ψ₁, ψ₂)` evaluated at the three vertices `(v₁, v₂, v₃)`. -/
theorem triangle_barycentric_kronecker (i j : Fin 3) :
    (![fun p ↦ 1 - trianglePsi1 p - trianglePsi2 p, trianglePsi1, trianglePsi2] i)
      (![triangleV1, triangleV2, triangleV3] j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [triangleDelta_eq]

/-- Exact barycentric reconstruction `(1 - ψ₁(p) - ψ₂(p)) • v₁ + ψ₁(p) • v₂ + ψ₂(p) • v₃ = p`
for every point `p ∈ ℝ²`. -/
theorem triangle_barycentric_combination (p : EuclideanSpace ℝ (Fin 2)) :
    (1 - trianglePsi1 p - trianglePsi2 p) • triangleV1 +
        trianglePsi1 p • triangleV2 + trianglePsi2 p • triangleV3 = p := by
  ext k
  fin_cases k <;>
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, trianglePsi1_apply, trianglePsi2_apply,
      triangleDelta_eq, triangleV1_zero, triangleV1_one, triangleV2_zero, triangleV2_one,
      triangleV3_zero, triangleV3_one]
    ring

/-- All three triangle vertices `v₁, v₂, v₃` lie on `triangleDomain.boundary`. -/
theorem triangleVertices_mem_boundary :
    triangleV1 ∈ triangleDomain.boundary ∧
      triangleV2 ∈ triangleDomain.boundary ∧
      triangleV3 ∈ triangleDomain.boundary := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LevelSetDomain.mem_boundary, triangleDomain_psi, trianglePsi1_v1, trianglePsi2_v1]
    norm_num
  · rw [LevelSetDomain.mem_boundary, triangleDomain_psi, trianglePsi1_v2, trianglePsi2_v2]
    norm_num
  · rw [LevelSetDomain.mem_boundary, triangleDomain_psi, trianglePsi1_v3, trianglePsi2_v3]
    norm_num

/-- Exact barycentric characterization of `triangleDomain.interior`:
`p ∈ triangleDomain.interior ↔ 0 < ψ₁(p) ∧ 0 < ψ₂(p) ∧ 0 < 1 - ψ₁(p) - ψ₂(p)`. -/
theorem mem_triangleDomain_interior {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ triangleDomain.interior ↔
      0 < trianglePsi1 p ∧ 0 < trianglePsi2 p ∧ 0 < 1 - trianglePsi1 p - trianglePsi2 p := by
  rw [LevelSetDomain.mem_interior, triangleDomain_psi, neg_lt_zero, lt_min_iff, lt_min_iff]

/-- The centroid `(v₁ + v₂ + v₃) / 3` lies inside `triangleDomain.interior`. -/
theorem triangleCentroid_mem_interior :
    ((1 / 3 : ℝ) • (triangleV1 + triangleV2 + triangleV3)) ∈ triangleDomain.interior := by
  rw [mem_triangleDomain_interior]
  simp only [trianglePsi1_apply, trianglePsi2_apply, triangleDelta_eq, WithLp.ofLp_smul,
    WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, triangleV1_zero, triangleV1_one,
    triangleV2_zero, triangleV2_one, triangleV3_zero, triangleV3_one]
  norm_num

private lemma triangle_psi_nonpos_bounds {p : EuclideanSpace ℝ (Fin 2)}
    (hp : triangleDomain.psi p ≤ 0) :
    p 0 ∈ Set.Icc (-9 / 10) (9 / 10) ∧ p 1 ∈ Set.Icc (-9 / 10) (9 / 10) := by
  rw [triangleDomain_psi, neg_nonpos, le_min_iff, le_min_iff] at hp
  obtain ⟨h1, h2, h3⟩ := hp
  have hb := triangle_barycentric_combination p
  have hx := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) hb
  have hy := congrArg (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) hb
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    triangleV1_zero, triangleV1_one, triangleV2_zero, triangleV2_one, triangleV3_zero,
    triangleV3_one] at hx hy
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- `triangleDomain.interior` is contained in the auxiliary square `[-1.1, 1.1] × [-1.1, 1.1]`. -/
theorem triangleDomain_interior_subset_auxBox :
    triangleDomain.interior ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1.1) 1.1 ∧ p 1 ∈ Set.Icc (-1.1) 1.1} := by
  intro p hp
  have hb := triangle_psi_nonpos_bounds (LevelSetDomain.mem_interior _ |>.mp hp).le
  exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
    ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩

/-- `triangleDomain.boundary` is contained in the auxiliary square `[-1.1, 1.1] × [-1.1, 1.1]`. -/
theorem triangleDomain_boundary_subset_auxBox :
    triangleDomain.boundary ⊆
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (-1.1) 1.1 ∧ p 1 ∈ Set.Icc (-1.1) 1.1} := by
  intro p hp
  have hb := triangle_psi_nonpos_bounds (LevelSetDomain.mem_boundary _ |>.mp hp).le
  exact ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
    ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩

end Papers.arxiv_2211_06133
