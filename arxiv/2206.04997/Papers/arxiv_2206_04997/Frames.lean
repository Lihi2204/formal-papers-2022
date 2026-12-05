module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. D. Anderson, "Dynamics of a Rotated
   Orthogonal Gravitational Wedge Billiard", arXiv:2206.04997 (v1),
   https://arxiv.org/abs/2206.04997, DOI: https://doi.org/10.1142/S0218127423501365. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04997.Geometry
public import PaperLib.Dynamics.Billiard.PolygonalUnfolding

/-!
# Planar Rotations and Reference Frames for the Rotated Orthogonal Wedge Billiard

Planar rotation matrices $R_\varphi \in SO(2)$ (reusing `Dynamics.rotMatrix` from
`PaperLib.Dynamics.Billiard.PolygonalUnfolding`), isometric rotation equivalences on `Plane`,
dynamic polar frame $\mathcal{B}_R(\varphi)$, fixed wall-aligned frame $\mathcal{B}_W(\theta)$,
inward-normal boundary frame `basisBInward` on $\partial\mathcal{Q}_B$, change-of-basis matrices,
gravitational coordinate projections, and boundary angle specializations.

## Main declarations

- `Papers.arxiv_2206_04997.rotMatrix`, `Papers.arxiv_2206_04997.rotMatrix_det`,
  `Papers.arxiv_2206_04997.rotMatrix_mem_orthogonalGroup`,
  `Papers.arxiv_2206_04997.rotMatrix_mem_specialOrthogonalGroup`,
  `Papers.arxiv_2206_04997.rotMatrix_add`, `Papers.arxiv_2206_04997.rotMatrix_sub`,
  `Papers.arxiv_2206_04997.rotEquiv`: $2 \times 2$ counterclockwise rotation matrices and
  linear isometric equivalences on `Plane`.
- `Papers.arxiv_2206_04997.basisR`, `Papers.arxiv_2206_04997.basisW`,
  `Papers.arxiv_2206_04997.basisBInward`: dynamic polar orthonormal basis
  $\mathcal{B}_R(\varphi)$, wall-aligned orthonormal basis $\mathcal{B}_W(\theta)$, and
  inward-normal boundary frame on $\partial\mathcal{Q}_B$.
- `Papers.arxiv_2206_04997.basisC_toMatrix_basisR`,
  `Papers.arxiv_2206_04997.basisC_toMatrix_basisW`,
  `Papers.arxiv_2206_04997.basisR_toMatrix_basisW`,
  `Papers.arxiv_2206_04997.basisR_repr_eq_rel_basisW`,
  `Papers.arxiv_2206_04997.basisW_repr_eq_rel_basisR`,
  `Papers.arxiv_2206_04997.gravityR_coords`, `Papers.arxiv_2206_04997.gravityW_coords`,
  `Papers.arxiv_2206_04997.basisR_pi_div_two_sub`,
  `Papers.arxiv_2206_04997.basisR_pi_sub_zero`,
  `Papers.arxiv_2206_04997.basisR_pi_sub_one`,
  `Papers.arxiv_2206_04997.basisW_repr_pi_sub_zero`,
  `Papers.arxiv_2206_04997.basisW_repr_pi_sub_one`: exact change-of-basis matrices, coordinate
  transformations, gravitational projections, and wall specializations at
  $\varphi = \pi / 2 - \theta$ and $\varphi = \pi - \theta$.

## Source correspondence

Corresponds to `manuscript_rowb_arxiv.tex` (`arXiv:2206.04997`):

- : `basisR`, `basisW`.
- Appendix A: `rotMatrix`, `rotEquiv`, `basisR`, `basisW`,
  `basisC_toMatrix_basisR`, `basisC_toMatrix_basisW`, `basisW_zero_in_basisR`,
  `basisW_one_in_basisR`, `basisR_toMatrix_basisW`, `basisR_repr_eq_rel_basisW`,
  `basisW_repr_eq_rel_basisR`, `gravityR_coords`, `gravityW_coords`, `basisR_pi_div_two_sub`,
  `basisR_pi_sub_zero`, `basisR_pi_sub_one`, `basisW_repr_pi_sub_zero`,
  `basisW_repr_pi_sub_one`.

## Source discrepancy notes

- Appendix A contains three typographical misprints:
  (1) $[\bm{p}]_W = [\tilde{u}, \tilde{y}]^T$ instead of $[\tilde{u}, \tilde{w}]^T$,
  (2) $[\bm{p}]_R = R_{\pi/2-\theta}^T [\bm{p}]_C = R_{\pi/2-\theta}^T R_\varphi [\bm{p}]_R$
  instead of $[\bm{p}]_W = R_{\pi/2-\theta}^T [\bm{p}]_C = R_{\pi/2-\theta}^T R_\varphi
  [\bm{p}]_R$, and
  (3) in the final equation at $\varphi = \pi - \theta$, $[\tilde{u}, \tilde{w}]^T =
  [-\tilde{w}, \tilde{u}]^T$ instead of $[-\bar{w}, \bar{u}]^T$. All lemmas here prove the
  exact, consistent coordinate identities.
-/

@[expose] public section

open scoped Real InnerProductSpace Matrix

namespace Papers.arxiv_2206_04997

section Rotations

/-- The $2 \times 2$ counterclockwise rotation matrix $R_\varphi$. -/
noncomputable abbrev rotMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Dynamics.rotMatrix φ

/-- Definitional unfolding of `rotMatrix`. -/
lemma rotMatrix_def (φ : ℝ) :
    rotMatrix φ = Matrix.of ![![Real.cos φ, -Real.sin φ], ![Real.sin φ, Real.cos φ]] :=
  Dynamics.rotMatrix_def φ

/-- `(0, 0)` entry of `rotMatrix φ`. -/
@[simp, grind =]
lemma rotMatrix_zero_zero (φ : ℝ) : rotMatrix φ 0 0 = Real.cos φ := by
  rw [rotMatrix_def]; rfl

/-- `(0, 1)` entry of `rotMatrix φ`. -/
@[simp, grind =]
lemma rotMatrix_zero_one (φ : ℝ) : rotMatrix φ 0 1 = -Real.sin φ := by
  rw [rotMatrix_def]; rfl

/-- `(1, 0)` entry of `rotMatrix φ`. -/
@[simp, grind =]
lemma rotMatrix_one_zero (φ : ℝ) : rotMatrix φ 1 0 = Real.sin φ := by
  rw [rotMatrix_def]; rfl

/-- `(1, 1)` entry of `rotMatrix φ`. -/
@[simp, grind =]
lemma rotMatrix_one_one (φ : ℝ) : rotMatrix φ 1 1 = Real.cos φ := by
  rw [rotMatrix_def]; rfl

/-- At angle `0`, `rotMatrix 0` is the identity matrix. -/
@[simp]
lemma rotMatrix_zero : rotMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Transpose of `rotMatrix φ` equals `rotMatrix (-φ)`. -/
@[simp]
lemma rotMatrix_transpose (φ : ℝ) : (rotMatrix φ)ᵀ = rotMatrix (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Orthogonality: `R_φ^T * R_φ = 1`. -/
lemma rotMatrix_transpose_mul_self (φ : ℝ) : (rotMatrix φ)ᵀ * rotMatrix φ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq,
      Real.sin_sq_add_cos_sq]
  · ring
  · ring

/-- Orthogonality: `R_φ * R_φ^T = 1`. -/
lemma rotMatrix_mul_transpose_self (φ : ℝ) : rotMatrix φ * (rotMatrix φ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← sq, Real.cos_sq_add_sin_sq,
      Real.sin_sq_add_cos_sq]
  · ring
  · ring

/-- Determinant of `rotMatrix φ` is `1`. -/
@[simp]
lemma rotMatrix_det (φ : ℝ) : (rotMatrix φ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMatrix_zero_zero, rotMatrix_one_one, rotMatrix_zero_one, rotMatrix_one_zero,
    neg_mul, sub_neg_eq_add]
  simpa [sq] using Real.cos_sq_add_sin_sq φ

/-- `rotMatrix φ` belongs to the orthogonal group `O(2)`. -/
lemma rotMatrix_mem_orthogonalGroup (φ : ℝ) :
    rotMatrix φ ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
  Dynamics.rotMatrix_mem_orthogonalGroup φ

/-- `rotMatrix φ` belongs to the special orthogonal group `SO(2)`. -/
lemma rotMatrix_mem_specialOrthogonalGroup (φ : ℝ) :
    rotMatrix φ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ :=
  Matrix.mem_specialOrthogonalGroup_iff.2 ⟨rotMatrix_mem_orthogonalGroup φ, rotMatrix_det φ⟩

/-- Multiplicativity of rotation matrices: `R_{φ₁ + φ₂} = R_{φ₁} * R_{φ₂}`. -/
lemma rotMatrix_add (φ₁ φ₂ : ℝ) : rotMatrix (φ₁ + φ₂) = rotMatrix φ₁ * rotMatrix φ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Difference of angles: `R_{φ₁ - φ₂} = R_{φ₁} * R_{φ₂}^T`. -/
lemma rotMatrix_sub (φ₁ φ₂ : ℝ) : rotMatrix (φ₁ - φ₂) = rotMatrix φ₁ * (rotMatrix φ₂)ᵀ := by
  rw [sub_eq_add_neg, rotMatrix_add, rotMatrix_transpose]

/-- Explicit entries of `rotMatrix (π / 2 - θ)`. -/
lemma rotMatrix_pi_div_two_sub (θ : ℝ) :
    rotMatrix (Real.pi / 2 - θ) = Matrix.of fun i j : Fin 2 =>
      match i, j with
      | 0, 0 => Real.sin θ
      | 0, 1 => -Real.cos θ
      | 1, 0 => Real.cos θ
      | 1, 1 => Real.sin θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Relative transition matrix `R_φ^T * R_{π / 2 - θ}` between $\mathcal{B}_W$ and
$\mathcal{B}_R$. -/
lemma rotMatrix_transpose_mul_pi_div_two_sub (φ θ : ℝ) :
    (rotMatrix φ)ᵀ * rotMatrix (Real.pi / 2 - θ) = Matrix.of fun i j : Fin 2 =>
      match i, j with
      | 0, 0 => Real.sin (θ + φ)
      | 0, 1 => -Real.cos (θ + φ)
      | 1, 0 => Real.cos (θ + φ)
      | 1, 1 => Real.sin (θ + φ) := by
  rw [rotMatrix_transpose, ← rotMatrix_add]
  have h : -φ + (Real.pi / 2 - θ) = Real.pi / 2 - (θ + φ) := by ring
  rw [h, rotMatrix_pi_div_two_sub]

/-- Specialization of the relative transition matrix at `φ = π - θ`. -/
lemma rotMatrix_pi_sub_rel (θ : ℝ) :
    (rotMatrix (Real.pi - θ))ᵀ * rotMatrix (Real.pi / 2 - θ) = Matrix.of fun i j : Fin 2 =>
      match i, j with
      | 0, 0 => (0 : ℝ)
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => 0 := by
  rw [rotMatrix_transpose_mul_pi_div_two_sub]
  have h : θ + (Real.pi - θ) = Real.pi := by ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h]

/-- Counterclockwise rotation by `φ` on `Plane` as a `LinearIsometryEquiv`. -/
noncomputable def rotEquiv (φ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane where
  toFun v := mkPlane (Real.cos φ * v 0 - Real.sin φ * v 1)
    (Real.sin φ * v 0 + Real.cos φ * v 1)
  invFun v := mkPlane (Real.cos φ * v 0 + Real.sin φ * v 1)
    (-Real.sin φ * v 0 + Real.cos φ * v 1)
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i; fin_cases i <;> simp
    · linear_combination (v 0) * Real.cos_sq_add_sin_sq φ
    · linear_combination (v 1) * Real.cos_sq_add_sin_sq φ
  right_inv v := by
    ext i; fin_cases i <;> simp
    · linear_combination (v 0) * Real.cos_sq_add_sin_sq φ
    · linear_combination (v 1) * Real.cos_sq_add_sin_sq φ
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, LinearEquiv.coe_mk]
    change (Real.cos φ * v 0 - Real.sin φ * v 1) ^ 2 +
      (Real.sin φ * v 0 + Real.cos φ * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq φ

/-- Explicit coordinate formula for `rotEquiv φ v`. -/
lemma rotEquiv_apply (φ : ℝ) (v : Plane) :
    rotEquiv φ v = mkPlane (Real.cos φ * v 0 - Real.sin φ * v 1)
      (Real.sin φ * v 0 + Real.cos φ * v 1) := rfl

/-- First coordinate of `rotEquiv φ v`. -/
@[simp, grind =]
lemma rotEquiv_apply_zero (φ : ℝ) (v : Plane) :
    (rotEquiv φ v) 0 = Real.cos φ * v 0 - Real.sin φ * v 1 := rfl

/-- Second coordinate of `rotEquiv φ v`. -/
@[simp, grind =]
lemma rotEquiv_apply_one (φ : ℝ) (v : Plane) :
    (rotEquiv φ v) 1 = Real.sin φ * v 0 + Real.cos φ * v 1 := rfl

/-- Explicit coordinate formula for `(rotEquiv φ).symm v`. -/
lemma rotEquiv_symm_apply (φ : ℝ) (v : Plane) :
    (rotEquiv φ).symm v = mkPlane (Real.cos φ * v 0 + Real.sin φ * v 1)
      (-Real.sin φ * v 0 + Real.cos φ * v 1) := rfl

/-- First coordinate of `(rotEquiv φ).symm v`. -/
lemma rotEquiv_symm_apply_zero (φ : ℝ) (v : Plane) :
    ((rotEquiv φ).symm v) 0 = Real.cos φ * v 0 + Real.sin φ * v 1 := rfl

/-- Second coordinate of `(rotEquiv φ).symm v`. -/
lemma rotEquiv_symm_apply_one (φ : ℝ) (v : Plane) :
    ((rotEquiv φ).symm v) 1 = -Real.sin φ * v 0 + Real.cos φ * v 1 := rfl

/-- Rotation by `0` is the identity equivalence. -/
@[simp, grind =]
lemma rotEquiv_zero : rotEquiv 0 = LinearIsometryEquiv.refl ℝ Plane := by
  ext v i
  fin_cases i <;> simp

/-- The inverse of `rotEquiv φ` is `rotEquiv (-φ)`. -/
@[simp, grind =]
lemma rotEquiv_symm (φ : ℝ) : (rotEquiv φ).symm = rotEquiv (-φ) := by
  ext v i
  fin_cases i
  · simp [rotEquiv_symm_apply_zero, sub_eq_add_neg]
  · simp [rotEquiv_symm_apply_one]

/-- Composition of two planar rotations adds their angles. -/
lemma rotEquiv_trans (φ₁ φ₂ : ℝ) :
    (rotEquiv φ₁).trans (rotEquiv φ₂) = rotEquiv (φ₁ + φ₂) := by
  ext v i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

/-- Pointwise composition of two planar rotations. -/
lemma rotEquiv_comp (φ₁ φ₂ : ℝ) (v : Plane) :
    rotEquiv φ₂ (rotEquiv φ₁ v) = rotEquiv (φ₁ + φ₂) v := by
  rw [← rotEquiv_trans, LinearIsometryEquiv.trans_apply]

/-- Image of `ex` under `rotEquiv φ`. -/
lemma rotEquiv_ex (φ : ℝ) : rotEquiv φ ex = mkPlane (Real.cos φ) (Real.sin φ) := by
  ext i
  fin_cases i <;> simp

/-- Image of `ey` under `rotEquiv φ`. -/
lemma rotEquiv_ey (φ : ℝ) : rotEquiv φ ey = mkPlane (-Real.sin φ) (Real.cos φ) := by
  ext i
  fin_cases i <;> simp

/-- Evaluation of `rotEquiv` at `π / 2 - θ`. -/
lemma rotEquiv_pi_div_two_sub (θ : ℝ) (v : Plane) :
    rotEquiv (Real.pi / 2 - θ) v = mkPlane (Real.sin θ * v 0 - Real.cos θ * v 1)
      (Real.cos θ * v 0 + Real.sin θ * v 1) := by
  ext i
  fin_cases i <;> simp [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Evaluation of `rotEquiv (π / 2 - θ)` on `ex` gives `erW θ`. -/
lemma rotEquiv_pi_div_two_sub_ex (θ : ℝ) : rotEquiv (Real.pi / 2 - θ) ex = erW θ := by
  rw [rotEquiv_pi_div_two_sub, erW_def]
  simp

/-- Evaluation of `rotEquiv (π / 2 - θ)` on `ey` gives `eθW θ`. -/
lemma rotEquiv_pi_div_two_sub_ey (θ : ℝ) : rotEquiv (Real.pi / 2 - θ) ey = eθW θ := by
  rw [rotEquiv_pi_div_two_sub, eθW_def]
  simp

/-- Evaluation of `rotEquiv` at `π - θ`. -/
lemma rotEquiv_pi_sub (θ : ℝ) (v : Plane) :
    rotEquiv (Real.pi - θ) v = mkPlane (-Real.cos θ * v 0 - Real.sin θ * v 1)
      (Real.sin θ * v 0 - Real.cos θ * v 1) := by
  ext i
  fin_cases i
  · simp [Real.cos_pi_sub, Real.sin_pi_sub]
  · simp [Real.cos_pi_sub, Real.sin_pi_sub]; ring

/-- `rotEquiv φ` agrees with `Matrix.toEuclideanLin (rotMatrix φ)`. -/
lemma rotEquiv_toLinearMap_eq_toEuclideanLin (φ : ℝ) :
    (rotEquiv φ).toLinearMap = Matrix.toEuclideanLin (rotMatrix φ) := by
  ext v i
  fin_cases i <;> simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    sub_eq_add_neg]

end Rotations

section ReferenceFrames

/-- The dynamic rotated orthonormal basis $\mathcal{B}_R(\varphi) = \{\bm{\bar{e}}_r,
\bm{\bar{e}}_\varphi\}$ obtained by rotating $\mathcal{B}_C$ by $\varphi$. -/
noncomputable def basisR (φ : ℝ) : OrthonormalBasis (Fin 2) ℝ Plane :=
  basisC.map (rotEquiv φ)

/-- Definitional unfolding of `basisR`. -/
lemma basisR_def (φ : ℝ) : basisR φ = basisC.map (rotEquiv φ) := rfl

/-- First basis vector $\bm{\bar{e}}_r = (\cos\varphi, \sin\varphi)$ of $\mathcal{B}_R$. -/
@[simp, grind =]
lemma basisR_zero (φ : ℝ) : basisR φ 0 = mkPlane (Real.cos φ) (Real.sin φ) := by
  rw [basisR_def, OrthonormalBasis.map_apply, basisC_zero, rotEquiv_ex]

/-- Second basis vector $\bm{\bar{e}}_\varphi = (-\sin\varphi, \cos\varphi)$ of $\mathcal{B}_R$. -/
@[simp, grind =]
lemma basisR_one (φ : ℝ) : basisR φ 1 = mkPlane (-Real.sin φ) (Real.cos φ) := by
  rw [basisR_def, OrthonormalBasis.map_apply, basisC_one, rotEquiv_ey]

/-- First coordinate of a vector in $\mathcal{B}_R(\varphi)$. -/
@[simp, grind =]
lemma basisR_repr_zero (φ : ℝ) (v : Plane) :
    (basisR φ).repr v 0 = Real.cos φ * v 0 + Real.sin φ * v 1 := by
  rw [OrthonormalBasis.repr_apply_apply, basisR_zero, inner_plane]
  simp

/-- Second coordinate of a vector in $\mathcal{B}_R(\varphi)$. -/
@[simp, grind =]
lemma basisR_repr_one (φ : ℝ) (v : Plane) :
    (basisR φ).repr v 1 = -Real.sin φ * v 0 + Real.cos φ * v 1 := by
  rw [OrthonormalBasis.repr_apply_apply, basisR_one, inner_plane]
  simp

/-- Coordinate vector of `v` in $\mathcal{B}_R(\varphi)$. -/
lemma basisR_repr_apply (φ : ℝ) (v : Plane) :
    (basisR φ).repr v = mkPlane (Real.cos φ * v 0 + Real.sin φ * v 1)
      (-Real.sin φ * v 0 + Real.cos φ * v 1) := by
  ext i
  fin_cases i <;> simp

/-- Matrix representation `[v]_R = R_φ^T [v]_C`. -/
lemma basisR_repr_eq_transpose_mulVec (φ : ℝ) (v : Plane) :
    (basisR φ).repr v = WithLp.toLp 2 ((rotMatrix φ)ᵀ *ᵥ v.ofLp) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Reconstruction of a vector from its $\mathcal{B}_R(\varphi)$ coordinates. -/
lemma basisR_repr_symm_mkPlane (φ xBar yBar : ℝ) :
    (basisR φ).repr.symm (mkPlane xBar yBar) =
      mkPlane (Real.cos φ * xBar - Real.sin φ * yBar)
        (Real.sin φ * xBar + Real.cos φ * yBar) := by
  have h1 : (basisR φ).repr (mkPlane (Real.cos φ * xBar - Real.sin φ * yBar)
      (Real.sin φ * xBar + Real.cos φ * yBar)) = mkPlane xBar yBar := by
    ext i
    fin_cases i <;> simp
    · linear_combination xBar * Real.cos_sq_add_sin_sq φ
    · linear_combination yBar * Real.cos_sq_add_sin_sq φ
  exact (basisR φ).repr.symm_apply_eq.mpr h1.symm

/-- The fixed wall-aligned orthonormal basis $\mathcal{B}_W(\theta) = \{\bm{\tilde{e}}_r,
\bm{\tilde{e}}_\theta\} = \mathcal{B}_R(\pi / 2 - \theta)$. -/
noncomputable def basisW (θ : ℝ) : OrthonormalBasis (Fin 2) ℝ Plane :=
  basisR (Real.pi / 2 - θ)

/-- Definitional unfolding of `basisW`. -/
lemma basisW_def (θ : ℝ) : basisW θ = basisR (Real.pi / 2 - θ) := rfl

/-- First basis vector $\bm{\tilde{e}}_r$ of $\mathcal{B}_W(\theta)$ equals `erW θ`. -/
@[simp, grind =]
lemma basisW_zero (θ : ℝ) : basisW θ 0 = erW θ := by
  rw [basisW_def, basisR_zero, erW_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Second basis vector $\bm{\tilde{e}}_\theta$ of $\mathcal{B}_W(\theta)$ equals `eθW θ`. -/
@[simp, grind =]
lemma basisW_one (θ : ℝ) : basisW θ 1 = eθW θ := by
  rw [basisW_def, basisR_one, eθW_def, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- First coordinate of a vector in $\mathcal{B}_W(\theta)$. -/
@[simp, grind =]
lemma basisW_repr_zero (θ : ℝ) (v : Plane) :
    (basisW θ).repr v 0 = v 0 * Real.sin θ + v 1 * Real.cos θ := by
  rw [basisW_def, basisR_repr_zero, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  ring

/-- Second coordinate of a vector in $\mathcal{B}_W(\theta)$. -/
@[simp, grind =]
lemma basisW_repr_one (θ : ℝ) (v : Plane) :
    (basisW θ).repr v 1 = -v 0 * Real.cos θ + v 1 * Real.sin θ := by
  rw [basisW_def, basisR_repr_one, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  ring

/-- Coordinate vector of `v` in $\mathcal{B}_W(\theta)$. -/
lemma basisW_repr_apply (θ : ℝ) (v : Plane) :
    (basisW θ).repr v = mkPlane (v 0 * Real.sin θ + v 1 * Real.cos θ)
      (-v 0 * Real.cos θ + v 1 * Real.sin θ) := by
  ext i
  fin_cases i <;> simp

/-- Matrix representation `[v]_W = R_{\pi / 2 - \theta}^T [v]_C`. -/
lemma basisW_repr_eq_transpose_mulVec (θ : ℝ) (v : Plane) :
    (basisW θ).repr v = WithLp.toLp 2 ((rotMatrix (Real.pi / 2 - θ))ᵀ *ᵥ v.ofLp) := by
  rw [basisW_def, basisR_repr_eq_transpose_mulVec]

/-- Reconstruction of a vector from its $\mathcal{B}_W(\theta)$ coordinates. -/
lemma basisW_repr_symm_mkPlane (θ xTilde yTilde : ℝ) :
    (basisW θ).repr.symm (mkPlane xTilde yTilde) =
      mkPlane (Real.sin θ * xTilde - Real.cos θ * yTilde)
        (Real.cos θ * xTilde + Real.sin θ * yTilde) := by
  rw [basisW_def, basisR_repr_symm_mkPlane, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]

/-- Relative rotation mapping $\mathcal{B}_R(\varphi)$ to $\mathcal{B}_W(\theta)$. -/
lemma basisW_eq_basisR_map (φ θ : ℝ) :
    basisW θ = (basisR φ).map (rotEquiv (Real.pi / 2 - θ - φ)) := by
  apply DFunLike.coe_injective
  funext i
  dsimp [basisW_def, basisR_def]
  rw [rotEquiv_comp, add_sub_cancel]

private lemma inner_basisR_zero_basisW_zero (φ θ : ℝ) :
    ⟪basisR φ 0, basisW θ 0⟫_ℝ = Real.sin (θ + φ) := by
  simp [inner_plane, Real.sin_add]
  ring

private lemma inner_basisR_one_basisW_zero (φ θ : ℝ) :
    ⟪basisR φ 1, basisW θ 0⟫_ℝ = Real.cos (θ + φ) := by
  simp [inner_plane, Real.cos_add]
  ring

private lemma inner_basisR_zero_basisW_one (φ θ : ℝ) :
    ⟪basisR φ 0, basisW θ 1⟫_ℝ = -Real.cos (θ + φ) := by
  simp [inner_plane, Real.cos_add]
  ring

private lemma inner_basisR_one_basisW_one (φ θ : ℝ) :
    ⟪basisR φ 1, basisW θ 1⟫_ℝ = Real.sin (θ + φ) := by
  simp [inner_plane, Real.sin_add]
  ring

/-- Expansion of $\bm{\tilde{e}}_r$ in the dynamic basis $\mathcal{B}_R(\varphi)$. -/
lemma basisW_zero_in_basisR (φ θ : ℝ) :
    basisW θ 0 = Real.sin (θ + φ) • basisR φ 0 + Real.cos (θ + φ) • basisR φ 1 := by
  have h := ((basisR φ).sum_repr' (basisW θ 0)).symm
  rw [Fin.sum_univ_two, inner_basisR_zero_basisW_zero, inner_basisR_one_basisW_zero] at h
  exact h

/-- Expansion of $\bm{\tilde{e}}_\theta$ in the dynamic basis $\mathcal{B}_R(\varphi)$. -/
lemma basisW_one_in_basisR (φ θ : ℝ) :
    basisW θ 1 = -Real.cos (θ + φ) • basisR φ 0 + Real.sin (θ + φ) • basisR φ 1 := by
  have h := ((basisR φ).sum_repr' (basisW θ 1)).symm
  rw [Fin.sum_univ_two, inner_basisR_zero_basisW_one, inner_basisR_one_basisW_one] at h
  exact h

/-- Change-of-basis matrix from $\mathcal{B}_R(\varphi)$ to $\mathcal{B}_C$ equals
$R_\varphi$. -/
lemma basisC_toMatrix_basisR (φ : ℝ) :
    basisC.toBasis.toMatrix (basisR φ).toBasis = rotMatrix φ := by
  ext i j
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, basisC_repr_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Change-of-basis matrix from $\mathcal{B}_W(\theta)$ to $\mathcal{B}_C$ equals
$R_{\pi / 2 - \theta}$. -/
lemma basisC_toMatrix_basisW (θ : ℝ) :
    basisC.toBasis.toMatrix (basisW θ).toBasis = rotMatrix (Real.pi / 2 - θ) :=
  basisC_toMatrix_basisR (Real.pi / 2 - θ)

/-- Change-of-basis matrix from $\mathcal{B}_W(\theta)$ to $\mathcal{B}_R(\varphi)$ equals
$R_\varphi^T R_{\pi / 2 - \theta}$. -/
lemma basisR_toMatrix_basisW (φ θ : ℝ) :
    (basisR φ).toBasis.toMatrix (basisW θ).toBasis =
      (rotMatrix φ)ᵀ * rotMatrix (Real.pi / 2 - θ) := by
  rw [rotMatrix_transpose_mul_pi_div_two_sub]
  ext i j
  rw [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  fin_cases i <;> fin_cases j
  · exact inner_basisR_zero_basisW_zero φ θ
  · exact inner_basisR_zero_basisW_one φ θ
  · exact inner_basisR_one_basisW_zero φ θ
  · exact inner_basisR_one_basisW_one φ θ

/-- Componentwise transformation from $\mathcal{B}_W(\theta)$ to $\mathcal{B}_R(\varphi)$:
first component. -/
lemma basisR_repr_zero_eq_basisW (φ θ : ℝ) (v : Plane) :
    (basisR φ).repr v 0 =
      Real.sin (θ + φ) * (basisW θ).repr v 0 - Real.cos (θ + φ) * (basisW θ).repr v 1 := by
  have hv : v = (basisW θ).repr v 0 • basisW θ 0 + (basisW θ).repr v 1 • basisW θ 1 := by
    simpa [Fin.sum_univ_two] using ((basisW θ).sum_repr v).symm
  rw [OrthonormalBasis.repr_apply_apply]
  conv_lhs => rw [hv]
  simp only [inner_add_right, inner_smul_right, inner_basisR_zero_basisW_zero,
    inner_basisR_zero_basisW_one]
  ring

/-- Componentwise transformation from $\mathcal{B}_W(\theta)$ to $\mathcal{B}_R(\varphi)$:
second component. -/
lemma basisR_repr_one_eq_basisW (φ θ : ℝ) (v : Plane) :
    (basisR φ).repr v 1 =
      Real.cos (θ + φ) * (basisW θ).repr v 0 + Real.sin (θ + φ) * (basisW θ).repr v 1 := by
  have hv : v = (basisW θ).repr v 0 • basisW θ 0 + (basisW θ).repr v 1 • basisW θ 1 := by
    simpa [Fin.sum_univ_two] using ((basisW θ).sum_repr v).symm
  rw [OrthonormalBasis.repr_apply_apply]
  conv_lhs => rw [hv]
  simp only [inner_add_right, inner_smul_right, inner_basisR_one_basisW_zero,
    inner_basisR_one_basisW_one]
  ring

/-- Matrix transformation `[v]_R = R_φ^T R_{\pi / 2 - \theta} [v]_W`. -/
lemma basisR_repr_eq_rel_basisW (φ θ : ℝ) (v : Plane) :
    (basisR φ).repr v =
      WithLp.toLp 2 (((rotMatrix φ)ᵀ * rotMatrix (Real.pi / 2 - θ)) *ᵥ
        ((basisW θ).repr v).ofLp) := by
  rw [rotMatrix_transpose_mul_pi_div_two_sub]
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using
      basisR_repr_zero_eq_basisW φ θ v
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      basisR_repr_one_eq_basisW φ θ v

/-- Componentwise transformation from $\mathcal{B}_R(\varphi)$ to $\mathcal{B}_W(\theta)$:
first component. -/
lemma basisW_repr_zero_eq_basisR (φ θ : ℝ) (v : Plane) :
    (basisW θ).repr v 0 =
      Real.sin (θ + φ) * (basisR φ).repr v 0 + Real.cos (θ + φ) * (basisR φ).repr v 1 := by
  have hv : v = (basisR φ).repr v 0 • basisR φ 0 + (basisR φ).repr v 1 • basisR φ 1 := by
    simpa [Fin.sum_univ_two] using ((basisR φ).sum_repr v).symm
  rw [OrthonormalBasis.repr_apply_apply]
  conv_lhs => rw [hv]
  simp only [inner_add_right, inner_smul_right]
  rw [show ⟪basisW θ 0, basisR φ 0⟫_ℝ = Real.sin (θ + φ) from
      (real_inner_comm _ _).trans (inner_basisR_zero_basisW_zero φ θ),
    show ⟪basisW θ 0, basisR φ 1⟫_ℝ = Real.cos (θ + φ) from
      (real_inner_comm _ _).trans (inner_basisR_one_basisW_zero φ θ)]
  ring

/-- Componentwise transformation from $\mathcal{B}_R(\varphi)$ to $\mathcal{B}_W(\theta)$:
second component. -/
lemma basisW_repr_one_eq_basisR (φ θ : ℝ) (v : Plane) :
    (basisW θ).repr v 1 =
      -Real.cos (θ + φ) * (basisR φ).repr v 0 + Real.sin (θ + φ) * (basisR φ).repr v 1 := by
  have hv : v = (basisR φ).repr v 0 • basisR φ 0 + (basisR φ).repr v 1 • basisR φ 1 := by
    simpa [Fin.sum_univ_two] using ((basisR φ).sum_repr v).symm
  rw [OrthonormalBasis.repr_apply_apply]
  conv_lhs => rw [hv]
  simp only [inner_add_right, inner_smul_right]
  rw [show ⟪basisW θ 1, basisR φ 0⟫_ℝ = -Real.cos (θ + φ) from
      (real_inner_comm _ _).trans (inner_basisR_zero_basisW_one φ θ),
    show ⟪basisW θ 1, basisR φ 1⟫_ℝ = Real.sin (θ + φ) from
      (real_inner_comm _ _).trans (inner_basisR_one_basisW_one φ θ)]
  ring

/-- Matrix transformation `[v]_W = R_{\pi / 2 - \theta}^T R_\varphi [v]_R`. -/
lemma basisW_repr_eq_rel_basisR (φ θ : ℝ) (v : Plane) :
    (basisW θ).repr v =
      WithLp.toLp 2 (((rotMatrix (Real.pi / 2 - θ))ᵀ * rotMatrix φ) *ᵥ
        ((basisR φ).repr v).ofLp) := by
  have hmat : (rotMatrix (Real.pi / 2 - θ))ᵀ * rotMatrix φ =
      ((rotMatrix φ)ᵀ * rotMatrix (Real.pi / 2 - θ))ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hmat, rotMatrix_transpose_mul_pi_div_two_sub]
  ext i
  fin_cases i
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      basisW_repr_zero_eq_basisR φ θ v
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      basisW_repr_one_eq_basisR φ θ v

/-- First component of gravity in $\mathcal{B}_R(\varphi)$: `-\sin\varphi`. -/
lemma gravityR_coords_zero (φ : ℝ) : (basisR φ).repr gravityC 0 = -Real.sin φ := by
  simp

/-- Second component of gravity in $\mathcal{B}_R(\varphi)$: `-\cos\varphi`. -/
lemma gravityR_coords_one (φ : ℝ) : (basisR φ).repr gravityC 1 = -Real.cos φ := by
  simp

/-- Gravity coordinate vector in $\mathcal{B}_R(\varphi)$. -/
lemma gravityR_coords (φ : ℝ) :
    (basisR φ).repr gravityC = mkPlane (-Real.sin φ) (-Real.cos φ) := by
  ext i
  fin_cases i <;> simp

/-- First component of gravity in $\mathcal{B}_W(\theta)$: `-\cos\theta`. -/
lemma gravityW_coords_zero (θ : ℝ) : (basisW θ).repr gravityC 0 = -Real.cos θ := by
  simp

/-- Second component of gravity in $\mathcal{B}_W(\theta)$: `-\sin\theta`. -/
lemma gravityW_coords_one (θ : ℝ) : (basisW θ).repr gravityC 1 = -Real.sin θ := by
  simp

/-- Gravity coordinate vector in $\mathcal{B}_W(\theta)$. -/
lemma gravityW_coords (θ : ℝ) :
    (basisW θ).repr gravityC = mkPlane (-Real.cos θ) (-Real.sin θ) := by
  ext i
  fin_cases i <;> simp

/-- On $\partial\mathcal{Q}_A$ ($\varphi = \pi / 2 - \theta$), $\mathcal{B}_R$ coincides with
$\mathcal{B}_W$. -/
lemma basisR_pi_div_two_sub (θ : ℝ) : basisR (Real.pi / 2 - θ) = basisW θ := rfl

/-- On $\partial\mathcal{Q}_A$, coordinate representations in $\mathcal{B}_R(\pi / 2 - \theta)$ and
$\mathcal{B}_W(\theta)$ agree identically. -/
lemma basisR_pi_div_two_sub_repr (θ : ℝ) (v : Plane) :
    (basisR (Real.pi / 2 - θ)).repr v = (basisW θ).repr v := rfl

/-- On $\partial\mathcal{Q}_B$ ($\varphi = \pi - \theta$), the first basis vector of
$\mathcal{B}_R$ equals $\bm{\tilde{e}}_\theta$. -/
lemma basisR_pi_sub_zero (θ : ℝ) : basisR (Real.pi - θ) 0 = basisW θ 1 := by
  ext i
  fin_cases i <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]

/-- On $\partial\mathcal{Q}_B$ ($\varphi = \pi - \theta$), the second basis vector of
$\mathcal{B}_R$ equals $-\bm{\tilde{e}}_r$. -/
lemma basisR_pi_sub_one (θ : ℝ) : basisR (Real.pi - θ) 1 = -basisW θ 0 := by
  ext i
  fin_cases i <;> simp [Real.cos_pi_sub, Real.sin_pi_sub]

/-- On $\partial\mathcal{Q}_B$, $\bm{\tilde{e}}_r = -\bm{\bar{e}}_\varphi$. -/
lemma basisW_zero_eq_neg_basisR_pi_sub_one (θ : ℝ) :
    basisW θ 0 = -basisR (Real.pi - θ) 1 := by
  rw [basisR_pi_sub_one, neg_neg]

/-- On $\partial\mathcal{Q}_B$, $\bm{\tilde{e}}_\theta = \bm{\bar{e}}_r$. -/
lemma basisW_one_eq_basisR_pi_sub_zero (θ : ℝ) :
    basisW θ 1 = basisR (Real.pi - θ) 0 :=
  (basisR_pi_sub_zero θ).symm

/-- On $\partial\mathcal{Q}_B$, the first $\mathcal{B}_W$-component equals the negative of the
second $\mathcal{B}_R(\pi - \theta)$-component (`\tilde{u} = -\bar{w}`). -/
lemma basisW_repr_pi_sub_zero (θ : ℝ) (p : Plane) :
    (basisW θ).repr p 0 = -(basisR (Real.pi - θ)).repr p 1 := by
  have h := basisW_repr_zero_eq_basisR (Real.pi - θ) θ p
  have hsum : θ + (Real.pi - θ) = Real.pi := by ring
  simpa [hsum] using h

/-- On $\partial\mathcal{Q}_B$, the second $\mathcal{B}_W$-component equals the first
$\mathcal{B}_R(\pi - \theta)$-component (`\tilde{w} = \bar{u}`). -/
lemma basisW_repr_pi_sub_one (θ : ℝ) (p : Plane) :
    (basisW θ).repr p 1 = (basisR (Real.pi - θ)).repr p 0 := by
  have h := basisW_repr_one_eq_basisR (Real.pi - θ) θ p
  have hsum : θ + (Real.pi - θ) = Real.pi := by ring
  simpa [hsum] using h

/-- On $\partial\mathcal{Q}_B$, the first $\mathcal{B}_R(\pi - \theta)$-component equals the
second $\mathcal{B}_W$-component. -/
lemma basisR_pi_sub_repr_zero (θ : ℝ) (p : Plane) :
    (basisR (Real.pi - θ)).repr p 0 = (basisW θ).repr p 1 :=
  (basisW_repr_pi_sub_one θ p).symm

/-- On $\partial\mathcal{Q}_B$, the second $\mathcal{B}_R(\pi - \theta)$-component equals the
negative of the first $\mathcal{B}_W$-component. -/
lemma basisR_pi_sub_repr_one (θ : ℝ) (p : Plane) :
    (basisR (Real.pi - θ)).repr p 1 = -(basisW θ).repr p 0 := by
  rw [basisW_repr_pi_sub_zero, neg_neg]

/-- Change-of-basis matrix at $\varphi = \pi - \theta$ equals `[[0, 1], [-1, 0]]`. -/
lemma basisR_pi_sub_toMatrix_basisW (θ : ℝ) :
    (basisR (Real.pi - θ)).toBasis.toMatrix (basisW θ).toBasis =
      Matrix.of fun i j : Fin 2 =>
        match i, j with
        | 0, 0 => (0 : ℝ)
        | 0, 1 => 1
        | 1, 0 => -1
        | 1, 1 => 0 := by
  rw [basisR_toMatrix_basisW, rotMatrix_pi_sub_rel]

/-- The inward-normal frame on $\partial\mathcal{Q}_B$: tangent vector `eθW θ` along
$\partial\mathcal{Q}_B$ and inward normal `erW θ` pointing into the allowed region. -/
noncomputable def basisBInward (θ : ℝ) : OrthonormalBasis (Fin 2) ℝ Plane :=
  (basisW θ).reindex (Equiv.swap 0 1)

/-- Definitional unfolding of `basisBInward`. -/
lemma basisBInward_def (θ : ℝ) :
    basisBInward θ = (basisW θ).reindex (Equiv.swap 0 1) := rfl

/-- First basis vector of `basisBInward θ` is `eθW θ`. -/
@[simp, grind =]
lemma basisBInward_zero (θ : ℝ) : basisBInward θ 0 = eθW θ := by
  rw [basisBInward_def, OrthonormalBasis.reindex_apply]
  simp

/-- Second basis vector of `basisBInward θ` is `erW θ`. -/
@[simp, grind =]
lemma basisBInward_one (θ : ℝ) : basisBInward θ 1 = erW θ := by
  rw [basisBInward_def, OrthonormalBasis.reindex_apply]
  simp

/-- First coordinate in `basisBInward θ` is the second $\mathcal{B}_W(\theta)$-coordinate. -/
@[simp, grind =]
lemma basisBInward_repr_zero (θ : ℝ) (v : Plane) :
    (basisBInward θ).repr v 0 = (basisW θ).repr v 1 := by
  rw [basisBInward_def, OrthonormalBasis.repr_reindex]
  simp

/-- Second coordinate in `basisBInward θ` is the first $\mathcal{B}_W(\theta)$-coordinate. -/
@[simp, grind =]
lemma basisBInward_repr_one (θ : ℝ) (v : Plane) :
    (basisBInward θ).repr v 1 = (basisW θ).repr v 0 := by
  rw [basisBInward_def, OrthonormalBasis.repr_reindex]
  simp

/-- Relation between `basisBInward θ` and $\mathcal{B}_R(\pi - \theta)$ on the first coordinate. -/
lemma basisBInward_repr_zero_eq_basisR_pi_sub (θ : ℝ) (v : Plane) :
    (basisBInward θ).repr v 0 = (basisR (Real.pi - θ)).repr v 0 := by
  rw [basisBInward_repr_zero, basisW_repr_pi_sub_one]

/-- Relation between `basisBInward θ` and $\mathcal{B}_R(\pi - \theta)$ on the second coordinate
(the inward normal equals minus the outward normal $\bm{\bar{e}}_\varphi$). -/
lemma basisBInward_repr_one_eq_neg_basisR_pi_sub (θ : ℝ) (v : Plane) :
    (basisBInward θ).repr v 1 = -(basisR (Real.pi - θ)).repr v 1 := by
  rw [basisBInward_repr_one, basisW_repr_pi_sub_zero]

/-- Tangential component of gravity along $\partial\mathcal{Q}_B$ in `basisBInward θ`. -/
lemma gravityBInward_coords_zero (θ : ℝ) :
    (basisBInward θ).repr gravityC 0 = -Real.sin θ := by
  simp

/-- Inward-normal component of gravity on $\partial\mathcal{Q}_B$ in `basisBInward θ`. -/
lemma gravityBInward_coords_one (θ : ℝ) :
    (basisBInward θ).repr gravityC 1 = -Real.cos θ := by
  simp

/-- $\mathcal{B}_R(\varphi)$ is positively oriented (`det = 1`). -/
lemma det_basisC_toMatrix_basisR (φ : ℝ) :
    basisC.toBasis.det (basisR φ).toBasis = 1 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, basisC_repr_apply, basisR_zero, basisR_one,
    mkPlane_zero, mkPlane_one]
  linear_combination Real.cos_sq_add_sin_sq φ

/-- $\mathcal{B}_W(\theta)$ is positively oriented (`det = 1`). -/
lemma det_basisC_toMatrix_basisW (θ : ℝ) :
    basisC.toBasis.det (basisW θ).toBasis = 1 :=
  det_basisC_toMatrix_basisR (Real.pi / 2 - θ)

/-- `basisBInward θ` is negatively oriented (`det = -1`) because it flips the outward normal on
$\partial\mathcal{Q}_B$ to point inward. -/
lemma det_basisC_toMatrix_basisBInward (θ : ℝ) :
    basisC.toBasis.det (basisBInward θ).toBasis = -1 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, basisC_repr_apply, basisBInward_zero,
    basisBInward_one, eθW_zero, eθW_one, erW_zero, erW_one]
  linear_combination -(Real.cos_sq_add_sin_sq θ)

end ReferenceFrames

end Papers.arxiv_2206_04997
