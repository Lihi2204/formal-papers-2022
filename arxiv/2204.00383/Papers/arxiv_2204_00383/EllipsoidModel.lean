module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ran Gutin, "A visualisation for conveying the dynamics of iterative eigenvalue algorithms over
PSD matrices", arXiv:2204.00383 (2022-03-31), https://arxiv.org/abs/2204.00383. Original paper
copyright (c) 2022 Ran Gutin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_00383.Basic
public import Papers.arxiv_2204_00383.QRAlgorithm
public import Papers.arxiv_2204_00383.LRAlgorithm
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Order

/-!
# Cayley Transform Reduction and the PSD Ellipsoid Model

Formalization of the Cayley transform reduction of orthogonal matrices and the geometric
correspondence between `n × n` positive-semidefinite (PSD) matrices and origin-centred ellipsoids
in `EuclideanSpace ℝ (Fin n)` from `paper2.tex` (Section 2,
footnote 2, lines 114–116; Section 2, lines 120–129 and Observations 4, 9, 10, lines 168–193;
Section 2, lines 273–288; Section 3, lines 305–328):

- **Cayley transform reduction**: `cayleyTransform Q = (1 - Q) * (1 + Q)⁻¹` maps an orthogonal
  matrix `Q ∈ O(n)` with `IsUnit (1 + Q).det` to a skew-symmetric matrix `Aᵀ = -A`, whose
  negative square `-(A * A) = Aᵀ * A` is positive semidefinite.
- **PSD matrix ↔ ellipsoid correspondence**: `psdEllipsoid M` is the image of the Euclidean unit
  sphere `Metric.sphere 0 1` under `Matrix.toEuclideanLin M`. It is injective on the PSD cone
  (`psdEllipsoid_injective_on_posSemidef`) and every matrix ellipsoid `psdEllipsoid A` equals
  `psdEllipsoid M` for a unique PSD matrix `M = CFC.sqrt (A * Aᵀ)`
  (`exists_posSemidef_psdEllipsoid_eq`, `existsUnique_posSemidef_psdEllipsoid_eq`).
- **Geometric visualization properties**: semi-axis vectors and radius bound, positive scalar
  homogeneity (`psdEllipsoid_smul_of_pos`), congruence under orthogonal conjugation
  (`psdEllipsoid_conj_orthogonal`) and under QR and Cholesky/LR steps
  (`qrIterStep_psdEllipsoid_congruent`, `lrCholeskyStep_psdEllipsoid_congruent`), coordinate
  reflection invariance iff diagonal (`psdEllipsoid_reflection_invariant_iff_isDiag`), and uniform
  semi-axis shift `+ μ` under scalar identity shifts `M + μ • 1` (`eigenvalues₀_add_smul_one`,
  `eigenvalues_add_smul_one`).

## Main declarations

- **Cayley transform**: `cayleyTransform`, `cayleyTransform_def`, `cayleyTransform_skewSymm`,
  `neg_sq_posSemidef_of_skewSymm`, `cayleyTransform_neg_sq_posSemidef`.
- **Ellipsoid bijection**: `psdEllipsoid`, `psdEllipsoid_def`, `mem_psdEllipsoid_iff`,
  `psdEllipsoid_zero`, `psdEllipsoid_one`, `psdEllipsoid_injective_on_posSemidef`,
  `exists_posSemidef_psdEllipsoid_eq`, `existsUnique_posSemidef_psdEllipsoid_eq`.
- **Geometric properties**: `eigenvector_smul_eigenvalue_mem_psdEllipsoid`,
  `norm_le_eigenvalues₀_zero_of_mem_psdEllipsoid`, `psdEllipsoid_smul_eq_image_sphere`,
  `psdEllipsoid_smul_of_pos`, `psdEllipsoid_conj_orthogonal`,
  `orthogonallySimilar_psdEllipsoid_congruent`, `qrIterStep_psdEllipsoid_congruent`,
  `qrIterStep_iterate_psdEllipsoid_congruent`, `lrCholeskyStep_psdEllipsoid_congruent`,
  `lrCholeskyStep_iterate_psdEllipsoid_congruent`, `psdEllipsoid_reflection_invariant_iff_isDiag`,
  `eigenvalues₀_add_smul_one`, `eigenvalues_add_smul_one`.

## Source correspondence

- `paper2.tex`, Section 2 footnote 2 (lines 114–116):
  `cayleyTransform`, `cayleyTransform_skewSymm`, `neg_sq_posSemidef_of_skewSymm`,
  `cayleyTransform_neg_sq_posSemidef`.
- `paper2.tex`, Section 2 (lines 120–129, Footnote 3):
  `psdEllipsoid`, `psdEllipsoid_injective_on_posSemidef`, `exists_posSemidef_psdEllipsoid_eq`,
  `existsUnique_posSemidef_psdEllipsoid_eq`.
- `paper2.tex`, Section 2 Observations 4, 9, 10 (lines 168–193),
  lines 273–288, and Section 3 (lines 305–328): `psdEllipsoid_smul_of_pos`,
  `psdEllipsoid_conj_orthogonal`, `qrIterStep_psdEllipsoid_congruent`,
  `lrCholeskyStep_psdEllipsoid_congruent`, `psdEllipsoid_reflection_invariant_iff_isDiag`,
  `eigenvalues₀_add_smul_one`, `eigenvalues_add_smul_one`.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2204_00383

/-! ### 1. Cayley transform reduction of orthogonal matrices -/

section CayleyTransform

private lemma orthogonalGroup_mul_transpose_ell {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Q * Qᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ

private lemma orthogonalGroup_transpose_mul_ell {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : Qᵀ * Q = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ

/-- The Cayley transform `(1 - Q) * (1 + Q)⁻¹` of a real square matrix `Q`. -/
noncomputable def cayleyTransform {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - Q) * (1 + Q)⁻¹

/-- Definitional unfolding of `cayleyTransform`. -/
theorem cayleyTransform_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    cayleyTransform Q = (1 - Q) * (1 + Q)⁻¹ := by
  unfold cayleyTransform; rfl

/-- The Cayley transform of an orthogonal matrix `Q` (with `1 + Q` invertible) is skew-symmetric. -/
theorem cayleyTransform_skewSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hdet : IsUnit (1 + Q).det) :
    (cayleyTransform Q)ᵀ = -cayleyTransform Q := by
  have hdetT : IsUnit (1 + Qᵀ).det := by
    have htr : (1 + Q)ᵀ = 1 + Qᵀ := by simp
    rwa [← htr, Matrix.det_transpose]
  have hcomm : (1 + Qᵀ) * (1 - Q) = -((1 - Qᵀ) * (1 + Q)) := by
    have hQtQ : Qᵀ * Q = 1 := orthogonalGroup_transpose_mul_ell hQ
    calc
      (1 + Qᵀ) * (1 - Q) = 1 - Q + Qᵀ - Qᵀ * Q := by noncomm_ring
      _ = Qᵀ - Q := by rw [hQtQ]; abel
      _ = -(1 + Q - Qᵀ - Qᵀ * Q) := by rw [hQtQ]; abel
      _ = -((1 - Qᵀ) * (1 + Q)) := by noncomm_ring
  have hmul : (1 + Qᵀ) * ((1 - Q) * (1 + Q)⁻¹) = -(1 - Qᵀ) := by
    calc
      (1 + Qᵀ) * ((1 - Q) * (1 + Q)⁻¹)
          = ((1 + Qᵀ) * (1 - Q)) * (1 + Q)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = -((1 - Qᵀ) * ((1 + Q) * (1 + Q)⁻¹)) := by
        rw [hcomm, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(1 - Qᵀ) := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hsolve : (1 - Q) * (1 + Q)⁻¹ = -((1 + Qᵀ)⁻¹ * (1 - Qᵀ)) := by
    calc
      (1 - Q) * (1 + Q)⁻¹
          = ((1 + Qᵀ)⁻¹ * (1 + Qᵀ)) * ((1 - Q) * (1 + Q)⁻¹) := by
        rw [Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mul]
      _ = (1 + Qᵀ)⁻¹ * ((1 + Qᵀ) * ((1 - Q) * (1 + Q)⁻¹)) := by
        simp only [Matrix.mul_assoc]
      _ = -((1 + Qᵀ)⁻¹ * (1 - Qᵀ)) := by rw [hmul, Matrix.mul_neg]
  rw [cayleyTransform_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one]
  rw [hsolve, neg_neg]

/-- For any skew-symmetric real matrix `A` (`Aᵀ = -A`), the negated square `-(A * A)` is positive
semidefinite. -/
theorem neg_sq_posSemidef_of_skewSymm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = -A) :
    (-(A * A)).PosSemidef := by
  have heq : -(A * A) = Aᵀ * A := by rw [hA, Matrix.neg_mul]
  rw [heq]
  exact gramLeft_posSemidef A

/-- The negated square `-(cayleyTransform Q * cayleyTransform Q)` of the Cayley transform of an
orthogonal matrix `Q` (with `1 + Q` invertible) is positive semidefinite. -/
theorem cayleyTransform_neg_sq_posSemidef {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hdet : IsUnit (1 + Q).det) :
    (-(cayleyTransform Q * cayleyTransform Q)).PosSemidef :=
  neg_sq_posSemidef_of_skewSymm (cayleyTransform_skewSymm hQ hdet)

end CayleyTransform

/-! ### 2. One-to-one correspondence between PSD matrices and origin-centred ellipsoids -/

section EllipsoidBijection

private lemma mem_orthogonalGroup_iff_mem_unitaryGroup_ell {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Q ∈ Matrix.unitaryGroup (Fin n) ℝ := by
  refine ⟨fun h ↦ Matrix.mem_unitaryGroup_iff.mpr ?_,
    fun h ↦ (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_⟩
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp h
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp h

private lemma image_sphere_orthogonal {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    Set.image (Matrix.toEuclideanLin Q)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = Metric.sphere 0 1 := by
  let U : Matrix.unitaryGroup (Fin n) ℝ := ⟨Q, mem_orthogonalGroup_iff_mem_unitaryGroup_ell.mp hQ⟩
  let e := Matrix.UnitaryGroup.toLinearIsometryEquiv U
  have he : ∀ v : EuclideanSpace ℝ (Fin n), e v = Matrix.toEuclideanLin Q v :=
    fun v ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv_apply U v
  ext y
  simp only [Set.mem_image, mem_sphere_zero_iff_norm]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, ?_⟩⟩
  · rintro ⟨v, hv, rfl⟩
    rw [← he v, e.norm_map, hv]
  · rw [e.symm.norm_map, hy]
  · rw [← he, e.apply_symm_apply]

private lemma inner_toEuclideanLin_self_adjoint {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, Matrix.toEuclideanLin M v⟫_ℝ = ⟪Matrix.toEuclideanLin M u, v⟫_ℝ := by
  have hadj : (Matrix.toEuclideanLin M).adjoint = Matrix.toEuclideanLin M := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]
  rw [← LinearMap.adjoint_inner_right, hadj]

private lemma toEuclideanLin_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (A * B) u =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B u) := by
  change Matrix.toLpLin 2 2 (A * B) u = Matrix.toLpLin 2 2 A (Matrix.toLpLin 2 2 B u)
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma norm_toEuclideanLin_le_of_psdEllipsoid_eq {n : ℕ}
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (heq : Set.image (Matrix.toEuclideanLin M₁) (Metric.sphere 0 1) =
      Set.image (Matrix.toEuclideanLin M₂) (Metric.sphere 0 1))
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin M₁ u‖ ≤ ‖Matrix.toEuclideanLin M₂ u‖ := by
  by_cases hMu : Matrix.toEuclideanLin M₁ u = 0
  · simp [hMu]
  · set a := ‖Matrix.toEuclideanLin M₁ u‖
    have ha_pos : 0 < a := norm_pos_iff.mpr hMu
    let v : EuclideanSpace ℝ (Fin n) := a⁻¹ • Matrix.toEuclideanLin M₁ u
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos)]
      exact inv_mul_cancel₀ ha_pos.ne'
    have hv_mem : Matrix.toEuclideanLin M₁ v ∈
        Set.image (Matrix.toEuclideanLin M₂) (Metric.sphere 0 1) := by
      rw [← heq]
      exact ⟨v, mem_sphere_zero_iff_norm.mpr hv_norm, rfl⟩
    obtain ⟨w, hw_sph, hw_eq⟩ := hv_mem
    have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
    have hinner1 : ⟪u, Matrix.toEuclideanLin M₁ v⟫_ℝ = a := by
      rw [inner_toEuclideanLin_self_adjoint hM₁]
      simp only [v, inner_smul_right, real_inner_self_eq_norm_mul_norm, a]
      rw [← mul_assoc, inv_mul_cancel₀ ha_pos.ne', one_mul]
    have hinner2 : ⟪u, Matrix.toEuclideanLin M₁ v⟫_ℝ ≤ ‖Matrix.toEuclideanLin M₂ u‖ := by
      rw [← hw_eq, inner_toEuclideanLin_self_adjoint hM₂]
      calc
        ⟪Matrix.toEuclideanLin M₂ u, w⟫_ℝ ≤ ‖Matrix.toEuclideanLin M₂ u‖ * ‖w‖ :=
          real_inner_le_norm _ _
        _ = ‖Matrix.toEuclideanLin M₂ u‖ := by rw [hw_norm, mul_one]
    linarith

private lemma mul_self_eq_of_isHermitian_norm_eq {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (hnorm : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin M₁ u‖ = ‖Matrix.toEuclideanLin M₂ u‖) :
    M₁ * M₁ = M₂ * M₂ := by
  let D : Matrix (Fin n) (Fin n) ℝ := M₁ * M₁ - M₂ * M₂
  have hD_herm : D.IsHermitian := by
    have h1 : (M₁ * M₁).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM₁.eq]
    have h2 : (M₂ * M₂).IsHermitian := by
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, hM₂.eq]
    exact h1.sub h2
  have hquad : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, Matrix.toEuclideanLin D u⟫_ℝ = 0 := by
    intro u
    have hq1 : ⟪u, Matrix.toEuclideanLin (M₁ * M₁) u⟫_ℝ = ‖Matrix.toEuclideanLin M₁ u‖ ^ 2 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [inner_toEuclideanLin_self_adjoint hM₁, real_inner_self_eq_norm_sq]
    have hq2 : ⟪u, Matrix.toEuclideanLin (M₂ * M₂) u⟫_ℝ = ‖Matrix.toEuclideanLin M₂ u‖ ^ 2 := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      rw [inner_toEuclideanLin_self_adjoint hM₂, real_inner_self_eq_norm_sq]
    have hsub : Matrix.toEuclideanLin D u =
        Matrix.toEuclideanLin (M₁ * M₁) u - Matrix.toEuclideanLin (M₂ * M₂) u := by
      simp [D, map_sub]
    rw [hsub, inner_sub_right, hq1, hq2, hnorm u, sub_self]
  have hbilin : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, Matrix.toEuclideanLin D y⟫_ℝ = 0 := by
    intro x y
    have hpol := hquad (x + y)
    have hsym : ⟪y, Matrix.toEuclideanLin D x⟫_ℝ = ⟪x, Matrix.toEuclideanLin D y⟫_ℝ := by
      rw [inner_toEuclideanLin_self_adjoint hD_herm, real_inner_comm]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hquad x, hquad y, hsym]
      at hpol
    linarith
  have hD_zero : D = 0 := by
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun y ↦ ?_
    have hself := hbilin (Matrix.toEuclideanLin D y) y
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at hself
    simpa using hself
  exact sub_eq_zero.mp hD_zero

/-- The origin-centred ellipsoid in `EuclideanSpace ℝ (Fin n)` associated to a matrix `M`,
defined as the image of the Euclidean unit sphere `Metric.sphere 0 1` under
`Matrix.toEuclideanLin M`. -/
noncomputable def psdEllipsoid {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  Set.image (Matrix.toEuclideanLin M) (Metric.sphere 0 1)

/-- Definitional unfolding of `psdEllipsoid`. -/
theorem psdEllipsoid_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    psdEllipsoid M = Set.image (Matrix.toEuclideanLin M) (Metric.sphere 0 1) := by
  unfold psdEllipsoid; rfl

/-- Membership characterization for `psdEllipsoid M`: a point `y` lies on `psdEllipsoid M` if and
only if `y = Matrix.toEuclideanLin M v` for some unit vector `v` (`‖v‖ = 1`). -/
theorem mem_psdEllipsoid_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ psdEllipsoid M ↔
      ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ Matrix.toEuclideanLin M v = y := by
  simp [psdEllipsoid_def]

/-- In positive dimension (`[NeZero n]`), the ellipsoid of the zero matrix collapses to `{0}`. -/
theorem psdEllipsoid_zero (n : ℕ) [NeZero n] :
    psdEllipsoid (0 : Matrix (Fin n) (Fin n) ℝ) = {0} := by
  ext y
  simp only [mem_psdEllipsoid_iff, map_zero, LinearMap.zero_apply, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ?_⟩
  refine ⟨EuclideanSpace.single 0 1, ?_, hy.symm⟩
  simp

/-- The ellipsoid of the identity matrix is the Euclidean unit sphere `Metric.sphere 0 1`. -/
theorem psdEllipsoid_one (n : ℕ) :
    psdEllipsoid (1 : Matrix (Fin n) (Fin n) ℝ) = Metric.sphere 0 1 := by
  simp [psdEllipsoid_def]

/-- **Injectivity of the PSD-to-ellipsoid correspondence**: two `n × n` positive-semidefinite
matrices with the same origin-centred ellipsoid `psdEllipsoid M₁ = psdEllipsoid M₂` are equal. -/
theorem psdEllipsoid_injective_on_posSemidef {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : M₁.PosSemidef) (hM₂ : M₂.PosSemidef)
    (heq : psdEllipsoid M₁ = psdEllipsoid M₂) : M₁ = M₂ := by
  open scoped MatrixOrder in
  rw [psdEllipsoid_def, psdEllipsoid_def] at heq
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin M₁ u‖ = ‖Matrix.toEuclideanLin M₂ u‖ := fun u ↦
    le_antisymm
      (norm_toEuclideanLin_le_of_psdEllipsoid_eq hM₁.isHermitian hM₂.isHermitian heq u)
      (norm_toEuclideanLin_le_of_psdEllipsoid_eq hM₂.isHermitian hM₁.isHermitian heq.symm u)
  have hmul : M₁ * M₁ = M₂ * M₂ :=
    mul_self_eq_of_isHermitian_norm_eq hM₁.isHermitian hM₂.isHermitian hnorm
  have hsq : M₁ ^ 2 = M₂ ^ 2 := by simpa [sq] using hmul
  exact (CFC.sq_eq_sq_iff M₁ M₂ hM₁.nonneg hM₂.nonneg).mp hsq

/-- **Polar/PSD representation of arbitrary matrix ellipsoids**: for every real square matrix `A`,
the positive-semidefinite square root `M = CFC.sqrt (A * Aᵀ)` satisfies
`psdEllipsoid M = psdEllipsoid A`. -/
theorem exists_posSemidef_psdEllipsoid_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, M.PosSemidef ∧ psdEllipsoid M = psdEllipsoid A := by
  open scoped MatrixOrder in
  let S := A * Aᵀ
  have hS : S.PosSemidef := gramRight_posSemidef A
  let M := CFC.sqrt S
  have hM : M.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hMMt : M * Mᵀ = A * Aᵀ := hS.sqrt_mul_transpose_sqrt
  have hnorm_tr : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin Mᵀ u‖ = ‖Matrix.toEuclideanLin Aᵀ u‖ := by
    intro u
    have hsq : ‖Matrix.toEuclideanLin Mᵀ u‖ ^ 2 = ‖Matrix.toEuclideanLin Aᵀ u‖ ^ 2 := by
      calc
        ‖Matrix.toEuclideanLin Mᵀ u‖ ^ 2
            = ⟪Matrix.toEuclideanLin Mᵀ u, Matrix.toEuclideanLin Mᵀ u⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
        _ = ⟪u, Matrix.toEuclideanLin (M * Mᵀ) u⟫_ℝ := by
          have hadj : (Matrix.toEuclideanLin M).adjoint = Matrix.toEuclideanLin Mᵀ := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial]
          rw [toEuclideanLin_mul_apply, ← hadj, LinearMap.adjoint_inner_left]
        _ = ⟪u, Matrix.toEuclideanLin (A * Aᵀ) u⟫_ℝ := by rw [hMMt]
        _ = ⟪Matrix.toEuclideanLin Aᵀ u, Matrix.toEuclideanLin Aᵀ u⟫_ℝ := by
          have hadj : (Matrix.toEuclideanLin A).adjoint = Matrix.toEuclideanLin Aᵀ := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial]
          rw [toEuclideanLin_mul_apply, ← hadj, LinearMap.adjoint_inner_left]
        _ = ‖Matrix.toEuclideanLin Aᵀ u‖ ^ 2 := real_inner_self_eq_norm_sq _
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hker : LinearMap.ker (Matrix.toEuclideanLin Mᵀ) ≤
      LinearMap.ker (Matrix.toEuclideanLin Aᵀ) := by
    intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    have h0 : ‖Matrix.toEuclideanLin Aᵀ u‖ = 0 := by rw [← hnorm_tr u, hu, norm_zero]
    exact norm_eq_zero.mp h0
  let g_lin : LinearMap.range (Matrix.toEuclideanLin Mᵀ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Submodule.liftQ (LinearMap.ker (Matrix.toEuclideanLin Mᵀ))
      (Matrix.toEuclideanLin Aᵀ) hker).comp
      (Matrix.toEuclideanLin Mᵀ).quotKerEquivRange.symm.toLinearMap
  have hg_apply : ∀ u : EuclideanSpace ℝ (Fin n),
      g_lin ⟨Matrix.toEuclideanLin Mᵀ u, LinearMap.mem_range_self _ u⟩ =
        Matrix.toEuclideanLin Aᵀ u := by
    intro u
    change Submodule.liftQ _ _ hker
      ((Matrix.toEuclideanLin Mᵀ).quotKerEquivRange.symm
        ⟨Matrix.toEuclideanLin Mᵀ u, LinearMap.mem_range_self _ u⟩) = _
    have hq : (Matrix.toEuclideanLin Mᵀ).quotKerEquivRange.symm
        ⟨Matrix.toEuclideanLin Mᵀ u, LinearMap.mem_range_self _ u⟩ =
        Submodule.Quotient.mk u := by
      apply (Matrix.toEuclideanLin Mᵀ).quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    rw [hq, Submodule.liftQ_apply]
  let g_iso : LinearMap.range (Matrix.toEuclideanLin Mᵀ) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toLinearMap := g_lin
      norm_map' := fun y ↦ by
        obtain ⟨u, hu⟩ := y.2
        have hy : y = ⟨Matrix.toEuclideanLin Mᵀ u, LinearMap.mem_range_self _ u⟩ :=
          Subtype.ext hu.symm
        rw [hy, hg_apply u]
        exact (hnorm_tr u).symm }
  let φ : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := g_iso.extend
  let φ_equiv : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    φ.toLinearIsometryEquiv rfl
  obtain ⟨U, hU⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv_surjective φ_equiv
  let Q : Matrix (Fin n) (Fin n) ℝ := (U : Matrix (Fin n) (Fin n) ℝ)ᵀ
  have hQ_orth : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    have hU_orth : (U : Matrix (Fin n) (Fin n) ℝ) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      mem_orthogonalGroup_iff_mem_unitaryGroup_ell.mpr U.2
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
      rw [Matrix.transpose_transpose]
      exact orthogonalGroup_transpose_mul_ell hU_orth)
  have hUMt : (U : Matrix (Fin n) (Fin n) ℝ) * Mᵀ = Aᵀ := by
    apply Matrix.toEuclideanLin.injective
    refine LinearMap.ext fun u ↦ ?_
    have h1 : Matrix.toEuclideanLin ((U : Matrix (Fin n) (Fin n) ℝ) * Mᵀ) u =
        φ (Matrix.toEuclideanLin Mᵀ u) := by
      have hU_app : Matrix.UnitaryGroup.toLinearIsometryEquiv U
          (Matrix.toEuclideanLin Mᵀ u) = φ_equiv (Matrix.toEuclideanLin Mᵀ u) :=
        LinearIsometryEquiv.congr_fun hU _
      have hUe : Matrix.toEuclideanLin (U : Matrix (Fin n) (Fin n) ℝ)
          (Matrix.toEuclideanLin Mᵀ u) =
          Matrix.UnitaryGroup.toLinearIsometryEquiv U (Matrix.toEuclideanLin Mᵀ u) := by
        rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply]
      rw [toEuclideanLin_mul_apply, hUe, hU_app]
      rfl
    rw [h1]
    have h2 : φ (Matrix.toEuclideanLin Mᵀ u) =
        g_iso ⟨Matrix.toEuclideanLin Mᵀ u, LinearMap.mem_range_self _ u⟩ :=
      LinearIsometry.extend_apply g_iso ⟨Matrix.toEuclideanLin Mᵀ u, LinearMap.mem_range_self _ u⟩
    rw [h2]
    exact hg_apply u
  have hA_eq : A = M * Q := by
    calc
      A = (Aᵀ)ᵀ := (Matrix.transpose_transpose A).symm
      _ = ((U : Matrix (Fin n) (Fin n) ℝ) * Mᵀ)ᵀ := by rw [hUMt]
      _ = M * Q := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨M, hM, ?_⟩
  rw [hA_eq, psdEllipsoid_def, psdEllipsoid_def]
  have hcomp : Set.image (Matrix.toEuclideanLin (M * Q))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Set.image (Matrix.toEuclideanLin M)
        (Set.image (Matrix.toEuclideanLin Q) (Metric.sphere 0 1)) := by
    rw [Set.image_image]
    exact Set.image_congr fun v _ ↦ toEuclideanLin_mul_apply M Q v
  rw [hcomp, image_sphere_orthogonal hQ_orth]

/-- **Bijection between PSD matrices and origin-centred ellipsoids**: every matrix ellipsoid
`psdEllipsoid A` is represented by a unique positive-semidefinite matrix `M`. -/
theorem existsUnique_posSemidef_psdEllipsoid_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃! M : Matrix (Fin n) (Fin n) ℝ, M.PosSemidef ∧ psdEllipsoid M = psdEllipsoid A := by
  obtain ⟨M, hM, hEq⟩ := exists_posSemidef_psdEllipsoid_eq A
  exact ⟨M, ⟨hM, hEq⟩, fun M' ⟨hM', hEq'⟩ ↦
    psdEllipsoid_injective_on_posSemidef hM' hM (hEq'.trans hEq.symm)⟩

end EllipsoidBijection

/-! ### 3. Semi-axes, homogeneity, congruence, axis alignment, and shifting -/

section EllipsoidGeometry

private lemma image_sphere_smul_of_pos {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (c • ·) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 = Metric.sphere 0 c := by
  ext y
  simp only [Set.mem_image, mem_sphere_zero_iff_norm]
  refine ⟨?_, fun hy ↦ ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩⟩
  · rintro ⟨v, hv, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, hv, mul_one]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), hy, inv_mul_cancel₀ hc.ne']

/-- Every eigenvector `hM.eigenvectorBasis j` scaled by its eigenvalue `hM.eigenvalues j` is a
semi-axis point lying on `psdEllipsoid M`. -/
theorem eigenvector_smul_eigenvalue_mem_psdEllipsoid {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (j : Fin n) :
    (hM.eigenvalues j) • (hM.eigenvectorBasis j : EuclideanSpace ℝ (Fin n)) ∈ psdEllipsoid M := by
  rw [mem_psdEllipsoid_iff]
  refine ⟨hM.eigenvectorBasis j, hM.eigenvectorBasis.orthonormal.1 j, ?_⟩
  ext i
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrFun (hM.mulVec_eigenvectorBasis j) i

/-- Every point on the ellipsoid of a positive-semidefinite matrix `M` (for `0 < n`) has Euclidean
norm bounded by the largest semi-axis length `hM.isHermitian.eigenvalues₀ 0`. -/
theorem norm_le_eigenvalues₀_zero_of_mem_psdEllipsoid {n : ℕ} [NeZero n]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ psdEllipsoid M) :
    ‖y‖ ≤ hM.isHermitian.eigenvalues₀ 0 := by
  obtain ⟨v, hv, rfl⟩ := (mem_psdEllipsoid_iff M y).mp hy
  let b := hM.isHermitian.eigenvectorBasis
  let lmax := hM.isHermitian.eigenvalues₀ 0
  have hlmax_nonneg : 0 ≤ lmax := by
    have h0 := hM.eigenvalues_nonneg
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))) 0)
    rw [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h0
    exact h0
  have hl_le : ∀ j : Fin n, 0 ≤ hM.isHermitian.eigenvalues j ∧
      hM.isHermitian.eigenvalues j ≤ lmax := fun j ↦
    ⟨hM.eigenvalues_nonneg j, hM.isHermitian.eigenvalues₀_antitone (Fin.zero_le _)⟩
  have hcoeff : ∀ j : Fin n, ⟪b j, Matrix.toEuclideanLin M v⟫_ℝ =
      hM.isHermitian.eigenvalues j * ⟪b j, v⟫_ℝ := by
    intro j
    rw [inner_toEuclideanLin_self_adjoint hM.isHermitian]
    have hbj : Matrix.toEuclideanLin M (b j) = (hM.isHermitian.eigenvalues j) • b j := by
      ext i
      simpa [b, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrFun (hM.isHermitian.mulVec_eigenvectorBasis j) i
    rw [hbj, inner_smul_left, RCLike.conj_to_real]
  have hsq : ‖Matrix.toEuclideanLin M v‖ ^ 2 ≤ lmax ^ 2 := by
    calc
      ‖Matrix.toEuclideanLin M v‖ ^ 2
          = ∑ j : Fin n, ‖⟪b j, Matrix.toEuclideanLin M v⟫_ℝ‖ ^ 2 :=
        (b.sum_sq_norm_inner_right (Matrix.toEuclideanLin M v)).symm
      _ = ∑ j : Fin n, (hM.isHermitian.eigenvalues j) ^ 2 * ‖⟪b j, v⟫_ℝ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcoeff j, norm_mul, mul_pow, Real.norm_eq_abs (hM.isHermitian.eigenvalues j),
          sq_abs]
      _ ≤ ∑ j : Fin n, lmax ^ 2 * ‖⟪b j, v⟫_ℝ‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsq_j : (hM.isHermitian.eigenvalues j) ^ 2 ≤ lmax ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg (hl_le j).1, abs_of_nonneg hlmax_nonneg]
            exact (hl_le j).2)
        exact mul_le_mul_of_nonneg_right hsq_j (sq_nonneg _)
      _ = lmax ^ 2 * ∑ j : Fin n, ‖⟪b j, v⟫_ℝ‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = lmax ^ 2 * ‖v‖ ^ 2 := by rw [b.sum_sq_norm_inner_right v]
      _ = lmax ^ 2 := by rw [hv, one_pow, mul_one]
  exact (sq_le_sq₀ (norm_nonneg _) hlmax_nonneg).mp hsq

/-- Scaling a matrix `M` by `c > 0` sends the unit sphere to `Metric.sphere 0 c` under
`Matrix.toEuclideanLin M`. -/
theorem psdEllipsoid_smul_eq_image_sphere {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {c : ℝ} (hc : 0 < c) :
    psdEllipsoid (c • M) = Set.image (Matrix.toEuclideanLin M) (Metric.sphere 0 c) := by
  rw [psdEllipsoid_def, ← image_sphere_smul_of_pos hc, Set.image_image]
  refine Set.image_congr fun v _ ↦ ?_
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Positive scalar homogeneity of the ellipsoid correspondence (Observation 9): for `0 < c`,
`psdEllipsoid (c • M) = (c • ·) '' psdEllipsoid M`. -/
theorem psdEllipsoid_smul_of_pos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {c : ℝ} (hc : 0 < c) :
    psdEllipsoid (c • M) = (c • ·) '' psdEllipsoid M := by
  rw [psdEllipsoid_smul_eq_image_sphere M hc, ← image_sphere_smul_of_pos hc, psdEllipsoid_def,
    Set.image_image, Set.image_image]
  refine Set.image_congr fun v _ ↦ ?_
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Orthogonal conjugation of `M` by `Q ∈ O(n)` rotates/reflects the ellipsoid `psdEllipsoid M`
isometrically by `Matrix.toEuclideanLin Qᵀ` (Observation 10 and Section 3). -/
theorem psdEllipsoid_conj_orthogonal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    psdEllipsoid (Qᵀ * M * Q) = (Matrix.toEuclideanLin Qᵀ) '' psdEllipsoid M := by
  rw [psdEllipsoid_def, psdEllipsoid_def]
  have hcomp : Set.image (Matrix.toEuclideanLin (Qᵀ * M * Q))
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) =
      Set.image (Matrix.toEuclideanLin Qᵀ)
        (Set.image (Matrix.toEuclideanLin M)
          (Set.image (Matrix.toEuclideanLin Q) (Metric.sphere 0 1))) := by
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun v _ ↦ ?_
    rw [Matrix.mul_assoc, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
  rw [hcomp, image_sphere_orthogonal hQ]

/-- Orthogonally similar matrices have Euclidean-congruent ellipsoids. -/
theorem orthogonallySimilar_psdEllipsoid_congruent {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h : OrthogonallySimilar M₁ M₂) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      psdEllipsoid M₂ = (Matrix.toEuclideanLin Qᵀ) '' psdEllipsoid M₁ := by
  obtain ⟨Q, hQ, rfl⟩ := orthogonallySimilar_iff.mp h
  exact ⟨Q, hQ, psdEllipsoid_conj_orthogonal M₁ hQ⟩

/-- One naive QR iteration step produces a Euclidean-congruent ellipsoid (Observation 10). -/
theorem qrIterStep_psdEllipsoid_congruent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      psdEllipsoid (qrIterStep M) = (Matrix.toEuclideanLin Qᵀ) '' psdEllipsoid M :=
  orthogonallySimilar_psdEllipsoid_congruent (qrIterStep_orthogonallySimilar M)

/-- Every iterate `qrIterStep^[k] M` produces an ellipsoid Euclidean-congruent to
`psdEllipsoid M`. -/
theorem qrIterStep_iterate_psdEllipsoid_congruent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      psdEllipsoid (qrIterStep^[k] M) = (Matrix.toEuclideanLin Qᵀ) '' psdEllipsoid M :=
  orthogonallySimilar_psdEllipsoid_congruent (qrIterStep_iterate_orthogonallySimilar M k)

/-- One Cholesky / LR step on a PSD matrix produces a Euclidean-congruent ellipsoid
(Observation 10). -/
theorem lrCholeskyStep_psdEllipsoid_congruent {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      psdEllipsoid (lrCholeskyStep M) = (Matrix.toEuclideanLin Qᵀ) '' psdEllipsoid M :=
  orthogonallySimilar_psdEllipsoid_congruent (lrCholeskyStep_orthogonallySimilar hM)

/-- Every iterate `lrCholeskyStep^[k] M` of a PSD matrix produces an ellipsoid
Euclidean-congruent to `psdEllipsoid M`. -/
theorem lrCholeskyStep_iterate_psdEllipsoid_congruent {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (k : ℕ) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      psdEllipsoid (lrCholeskyStep^[k] M) = (Matrix.toEuclideanLin Qᵀ) '' psdEllipsoid M :=
  orthogonallySimilar_psdEllipsoid_congruent (lrCholeskyStep_iterate_orthogonallySimilar hM k)

/-- **Coordinate-axis alignment characterization (Observation 4)**: a positive-semidefinite
matrix `M` is diagonal if and only if its ellipsoid `psdEllipsoid M` is invariant under every
coordinate hyperplane reflection `Matrix.diagonal ε` (`ε i ^ 2 = 1`). -/
theorem psdEllipsoid_reflection_invariant_iff_isDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    M.IsDiag ↔ ∀ ε : Fin n → ℝ, (∀ i, ε i ^ 2 = 1) →
      (Matrix.toEuclideanLin (Matrix.diagonal ε)) '' psdEllipsoid M = psdEllipsoid M := by
  have horth : ∀ ε : Fin n → ℝ, (∀ i, ε i ^ 2 = 1) →
      Matrix.diagonal ε ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    intro ε hε
    refine (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr ?_
    ext i j
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, sq] using hε i
    · simp [Matrix.diagonal_transpose, hij]
  refine ⟨fun hdiag ε hε ↦ ?_, fun hinv ↦ ?_⟩
  · rw [← Matrix.diagonal_transpose ε, ← psdEllipsoid_conj_orthogonal M (horth ε hε)]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal]
      calc
        ε i * M i i * ε i = ε i ^ 2 * M i i := by ring
        _ = M i i := by rw [hε i, one_mul]
    · simp [Matrix.diagonal_transpose, Matrix.diagonal_mul, Matrix.mul_diagonal, hdiag hij]
  · intro i j hij
    let ε : Fin n → ℝ := fun k ↦ if k = i then -1 else 1
    have hε : ∀ k, ε k ^ 2 = 1 := fun k ↦ by
      dsimp only [ε]
      split_ifs <;> norm_num
    have himg : psdEllipsoid (Matrix.diagonal ε * M * Matrix.diagonal ε) = psdEllipsoid M := by
      have hconj := psdEllipsoid_conj_orthogonal M (horth ε hε)
      rw [Matrix.diagonal_transpose] at hconj
      exact hconj.trans (hinv ε hε)
    have hconj_psd : (Matrix.diagonal ε * M * Matrix.diagonal ε).PosSemidef := by
      have hsim : OrthogonallySimilar M (Matrix.diagonal ε * M * Matrix.diagonal ε) :=
        orthogonallySimilar_iff.mpr
          ⟨Matrix.diagonal ε, horth ε hε, by rw [Matrix.diagonal_transpose]⟩
      exact hsim.posSemidef hM
    have hmat := psdEllipsoid_injective_on_posSemidef hconj_psd hM himg
    have hentry := congrFun (congrFun hmat i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, ε, ↓reduceIte, hij.symm] at hentry
    linarith

/-- **Semi-axis shift under scalar identity shifts (Section 2, lines 273–288)**: for any real
Hermitian matrix `M` and shift `μ : ℝ`, every sorted eigenvalue (and hence every ellipsoid
semi-axis length when `M` and `M + μ • 1` are PSD) increases by `μ`. -/
theorem eigenvalues₀_add_smul_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (μ : ℝ)
    (hshift : (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
      by simpa [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul] using hM) :
    hshift.eigenvalues₀ = fun i ↦ hM.eigenvalues₀ i + μ := by
  have hdiag_eq : M + μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ _ hM.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ hM.eigenvalues i + μ) := by
    have hdiag : Matrix.diagonal (fun i ↦ hM.eigenvalues i + μ) =
        Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues) +
          μ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, map_add, map_smul, map_one, ← hM.spectral_theorem]
  have hchar : (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (hM.eigenvalues i + μ)) := by
    rw [hdiag_eq, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hroots : (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly.roots =
      Multiset.map (fun i : Fin n ↦ hM.eigenvalues i + μ) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hmult : Multiset.map hM.eigenvalues Finset.univ.val =
      Multiset.map hM.eigenvalues₀ Finset.univ.val := by
    have h1 : M.charpoly.roots = Multiset.map hM.eigenvalues Finset.univ.val := by
      have hr := hM.roots_charpoly_eq_eigenvalues
      simp only [Function.comp_def, RCLike.ofReal_real_eq_id] at hr
      exact hr
    have h2 : M.charpoly.roots = Multiset.map hM.eigenvalues₀ Finset.univ.val := by
      have hr := hM.roots_charpoly_eq_eigenvalues₀
      simp only [Function.comp_def, RCLike.ofReal_real_eq_id] at hr
      exact hr
    exact h1.symm.trans h2
  have hroots0 : (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly.roots =
      Multiset.map (fun i : Fin (Fintype.card (Fin n)) ↦ hM.eigenvalues₀ i + μ)
        Finset.univ.val := by
    calc
      (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).charpoly.roots
          = Multiset.map ((· + μ) ∘ hM.eigenvalues) Finset.univ.val := hroots
      _ = Multiset.map (· + μ) (Multiset.map hM.eigenvalues Finset.univ.val) := by
          rw [← Multiset.map_map]
      _ = Multiset.map (· + μ) (Multiset.map hM.eigenvalues₀ Finset.univ.val) := by rw [hmult]
      _ = Multiset.map (fun i : Fin (Fintype.card (Fin n)) ↦ hM.eigenvalues₀ i + μ)
            Finset.univ.val := by
          rw [Multiset.map_map]; rfl
  have hsort : List.ofFn hshift.eigenvalues₀ =
      List.ofFn (fun i : Fin (Fintype.card (Fin n)) ↦ hM.eigenvalues₀ i + μ) := by
    rw [← hshift.sort_roots_charpoly_eq_eigenvalues₀, hroots0, Fin.univ_val_map,
      Multiset.map_coe, List.map_ofFn, Function.comp_def, Multiset.coe_sort]
    have hre : (List.ofFn fun i : Fin (Fintype.card (Fin n)) ↦
        RCLike.re (hM.eigenvalues₀ i + μ)) =
        List.ofFn (fun i : Fin (Fintype.card (Fin n)) ↦ hM.eigenvalues₀ i + μ) := by
      simp only [RCLike.re_to_real]
    rw [hre]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact (hM.eigenvalues₀_antitone.add_const μ).sortedGE_ofFn
  exact List.ofFn_inj.mp hsort

/-- Indexed eigenvalue shift formula for `M + μ • 1`: every eigenvalue `hM.eigenvalues i`
increases by `μ`. -/
theorem eigenvalues_add_smul_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (μ : ℝ)
    (hshift : (M + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian :=
      by simpa [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul] using hM) :
    hshift.eigenvalues = fun i ↦ hM.eigenvalues i + μ := by
  ext i
  simp only [Matrix.IsHermitian.eigenvalues, eigenvalues₀_add_smul_one hM μ hshift]

end EllipsoidGeometry

end Papers.arxiv_2204_00383
