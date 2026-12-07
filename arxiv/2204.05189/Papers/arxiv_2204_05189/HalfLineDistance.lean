module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Nazari, Gonzalo Seco-Granados,
   Pontus Johannisson, Henk Wymeersch, "MmWave 6D Radio Localization with a Snapshot Observation
   from a Single BS", arXiv:2204.05189 (v2), https://arxiv.org/abs/2204.05189. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Half-Line Distance Optimization and Closest Point to Skew Lines

Formalizes Section IV-A Eq. (19), Section IV-B Eqs. (20)–(22), and Appendices B and C from
Mohammad A. Nazari, Gonzalo Seco-Granados, Pontus Johannisson, and Henk Wymeersch, *MmWave 6D
Radio Localization with a Snapshot Observation from a Single BS* (`arXiv:2204.05189v2`), proved
in Lean with standard Lean axioms.

## Main declarations

* `crossVec`, `norm_sq_crossVec`, `crossVec_ne_zero_iff_abs_inner_lt_one`: 3D cross product on
  `EuclideanSpace ℝ (Fin 3)` and Lagrange's norm-squared identity.
* `orthoProjMat`, `orthoProj`, `lineSqDist`, `isLeast_lineSqDist`: orthogonal projector
  `P_⊥(d) = I - d dᵀ`, idempotence, positive semidefiniteness, and Pythagorean full-line distance.
* `linePairSqDist`, `unconstrainedT1`, `unconstrainedT2`, `normalUnitDir`, `spanOrthoProjMat`:
  unconstrained skew-line optimality (Eqs. 40a–40b, `main.tex:1572`).
* `halfLineDistSq`, `halfLineDist`, `isLeast_halfLineDistSq`, `isLeast_halfLineDist`,
  `halfLineDist_eq_zero_iff_intersect`: closed-form KKT solution for shortest distance between two
  half-lines with non-strict boundary conditions (Appendix B, Eq. 19).
* `errataCheckDelta2Wrong`: literal source formula `p₁₂ᵀ P_⊥(d₁) p₁₂` for `δ̌₂²` in Appendix B.
* `skewLinesMatrix`, `skewLinesRHS`, `skewLinesClosestPoint`, `posDef_skewLinesMatrix`,
  `hasGradientAt_sum_lineSqDist`, `isLeast_sum_lineSqDist_skewLinesClosestPoint`,
  `skewLinesClosestPoint_eq_of_intersect`, `skewLinesClosestPoint_eq_midpoint`: least-squares
  closest point `A⁻¹ b` to two lines in 3D (Appendix C, Eqs. 20–22).

## Source correspondence

* `main.tex`: Section IV-A Eq. (19), Section IV-B Eqs. (20)–(22),
  Appendix B, and Appendix C.
-/

@[expose] public section

namespace Papers.arxiv_2204_05189

open scoped Real Matrix InnerProductSpace

noncomputable section

/-! ### 1. Inner-Product Bridge, Cross Product, and Orthogonal Projectors -/

section CrossAndProjector

/-- Inner product on `EuclideanSpace ℝ (Fin 3)` equals the coordinate dot product. -/
private theorem inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- Cross product of two vectors in `EuclideanSpace ℝ (Fin 3)`. -/
def crossVec (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Definitional unfolding of `crossVec`. -/
theorem crossVec_def (u v : EuclideanSpace ℝ (Fin 3)) :
    crossVec u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := rfl

/-- Coordinate evaluation of `crossVec`. -/
@[simp, grind =]
theorem crossVec_apply (u v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    crossVec u v i = (u.ofLp ⨯₃ v.ofLp) i := rfl

/-- Anticommutativity of `crossVec`. -/
@[simp]
theorem neg_crossVec (u v : EuclideanSpace ℝ (Fin 3)) :
    -crossVec u v = crossVec v u := by
  ext i
  change -(u.ofLp ⨯₃ v.ofLp) i = (v.ofLp ⨯₃ u.ofLp) i
  rw [← Pi.neg_apply, cross_anticomm]

/-- Self cross product vanishes. -/
@[simp]
theorem crossVec_self (u : EuclideanSpace ℝ (Fin 3)) : crossVec u u = 0 := by
  ext i; simp [crossVec_apply]

/-- `crossVec u v` is orthogonal to `u` on the right. -/
@[simp]
theorem inner_self_crossVec (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, crossVec u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct]; exact dot_self_cross u.ofLp v.ofLp

/-- `crossVec u v` is orthogonal to `v` on the right. -/
@[simp]
theorem inner_crossVec_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, crossVec u v⟫_ℝ = 0 := by
  rw [inner_eq_dotProduct]; exact dot_cross_self u.ofLp v.ofLp

/-- `crossVec u v` is orthogonal to `u` on the left. -/
@[simp]
theorem inner_crossVec_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec u v, u⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_crossVec]

/-- `crossVec u v` is orthogonal to `v` on the left. -/
@[simp]
theorem inner_crossVec_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec u v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_crossVec_self]

/-- Binet–Cauchy / Lagrange identity for the inner product of two cross products. -/
theorem inner_crossVec_crossVec (u v w x : EuclideanSpace ℝ (Fin 3)) :
    ⟪crossVec u v, crossVec w x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by
  simp only [inner_eq_dotProduct]
  exact cross_dot_cross u.ofLp v.ofLp w.ofLp x.ofLp

/-- Squared Euclidean norm of `crossVec d₁ d₂`. -/
theorem norm_sq_crossVec (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖crossVec d₁ d₂‖ ^ 2 = ‖d₁‖ ^ 2 * ‖d₂‖ ^ 2 - ⟪d₁, d₂⟫_ℝ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_crossVec_crossVec,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (x := d₂) (y := d₁)]
  ring

/-- Unit-vector specialization of `norm_sq_crossVec`. -/
theorem norm_sq_crossVec_of_unit {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) :
    ‖crossVec d₁ d₂‖ ^ 2 = 1 - ⟪d₁, d₂⟫_ℝ ^ 2 := by
  rw [norm_sq_crossVec, hd₁, hd₂]; ring

/-- Two unit vectors in `ℝ³` have nonzero cross product iff `|⟪d₁, d₂⟫_ℝ| < 1`. -/
theorem crossVec_ne_zero_iff_abs_inner_lt_one {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) :
    crossVec d₁ d₂ ≠ 0 ↔ |⟪d₁, d₂⟫_ℝ| < 1 := by
  rw [← norm_ne_zero_iff, ne_eq, ← sq_eq_zero_iff, norm_sq_crossVec_of_unit hd₁ hd₂,
    sub_eq_zero, eq_comm, ← ne_eq]
  have hle : |⟪d₁, d₂⟫_ℝ| ≤ 1 := by
    simpa [hd₁, hd₂] using abs_real_inner_le_norm d₁ d₂
  constructor
  · intro hne
    refine lt_of_le_of_ne hle ?_
    intro heq
    apply hne
    rw [← sq_abs, heq, one_pow]
  · intro hlt heq
    have : 1 ≤ |⟪d₁, d₂⟫_ℝ| := by nlinarith [sq_abs ⟪d₁, d₂⟫_ℝ, abs_nonneg ⟪d₁, d₂⟫_ℝ]
    linarith

/-- Orthogonal projector matrix `P_⊥(d) = I - d dᵀ` on `ℝ³`. -/
def orthoProjMat (d : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - Matrix.vecMulVec d d

/-- Definitional unfolding of `orthoProjMat`. -/
theorem orthoProjMat_def (d : Fin 3 → ℝ) :
    orthoProjMat d = 1 - Matrix.vecMulVec d d := rfl

/-- Entrywise evaluation of `orthoProjMat`. -/
@[simp, grind =]
theorem orthoProjMat_apply (d : Fin 3 → ℝ) (i j : Fin 3) :
    orthoProjMat d i j = (if i = j then 1 else 0) - d i * d j := by
  simp [orthoProjMat_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- `orthoProjMat d` is symmetric. -/
theorem isSymm_orthoProjMat (d : Fin 3 → ℝ) : (orthoProjMat d).IsSymm := by
  ext i j; simp [mul_comm, eq_comm]

/-- `orthoProjMat d` is Hermitian over `ℝ`. -/
theorem isHermitian_orthoProjMat (d : Fin 3 → ℝ) : (orthoProjMat d).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_orthoProjMat d)

/-- `orthoProjMat d` is idempotent whenever `d ⬝ᵥ d = 1`. -/
theorem orthoProjMat_mul_self {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    orthoProjMat d * orthoProjMat d = orthoProjMat d := by
  have hvv : Matrix.vecMulVec d d * Matrix.vecMulVec d d = Matrix.vecMulVec d d := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k : Fin 3, (d i * d k) * (d k * d j)
        = (d i * d j) * ∑ k : Fin 3, d k * d k := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = d i * d j := by change (d i * d j) * (d ⬝ᵥ d) = _; rw [hd, mul_one]
  calc orthoProjMat d * orthoProjMat d
      = (1 - Matrix.vecMulVec d d) * (1 - Matrix.vecMulVec d d) := rfl
    _ = 1 - Matrix.vecMulVec d d - Matrix.vecMulVec d d +
          Matrix.vecMulVec d d * Matrix.vecMulVec d d := by noncomm_ring
    _ = orthoProjMat d := by rw [hvv]; simp [orthoProjMat_def]

/-- Orthogonal projection of `u` onto the hyperplane perpendicular to `d`:
`u - ⟪d, u⟫_ℝ • d`. -/
def orthoProj (d u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  u - ⟪d, u⟫_ℝ • d

/-- Definitional unfolding of `orthoProj`. -/
theorem orthoProj_def (d u : EuclideanSpace ℝ (Fin 3)) :
    orthoProj d u = u - ⟪d, u⟫_ℝ • d := rfl

/-- Coordinate evaluation of `orthoProj`. -/
@[simp, grind =]
theorem orthoProj_apply (d u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    orthoProj d u i = u i - ⟪d, u⟫_ℝ * d i := rfl

/-- Matrix action of `orthoProjMat` matches `orthoProj`. -/
theorem toLp_orthoProjMat_mulVec (d u : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (orthoProjMat d.ofLp *ᵥ u.ofLp) = orthoProj d u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, orthoProjMat_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, orthoProj_apply,
    inner_eq_dotProduct]
  have hsum : ∑ j : Fin 3, d.ofLp i * d.ofLp j * u.ofLp j =
      (d.ofLp ⬝ᵥ u.ofLp) * d.ofLp i := by
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]; rfl

/-- `orthoProjMat d` is positive semidefinite whenever `d ⬝ᵥ d = 1`. -/
theorem posSemidef_orthoProjMat {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    (orthoProjMat d).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_orthoProjMat d) fun x ↦ ?_
  let d' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 d
  let x' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  have hd' : ‖d'‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by
      rw [one_pow, ← real_inner_self_eq_norm_sq, inner_eq_dotProduct]; exact hd)
  have hval : star x ⬝ᵥ (orthoProjMat d *ᵥ x) = ‖x'‖ ^ 2 - ⟪d', x'⟫_ℝ ^ 2 := by
    rw [star_trivial, ← real_inner_self_eq_norm_sq]
    change x'.ofLp ⬝ᵥ (orthoProjMat d'.ofLp *ᵥ x'.ofLp) = ⟪x', x'⟫_ℝ - ⟪d', x'⟫_ℝ ^ 2
    rw [← inner_eq_dotProduct x' (WithLp.toLp 2 (orthoProjMat d'.ofLp *ᵥ x'.ofLp)),
      toLp_orthoProjMat_mulVec, orthoProj_def, inner_sub_right, inner_smul_right,
      real_inner_comm (x := x') (y := d')]
    ring
  rw [hval, sub_nonneg]
  have hcs := abs_real_inner_le_norm d' x'
  rw [hd', one_mul] at hcs
  nlinarith [abs_nonneg ⟪d', x'⟫_ℝ, sq_abs ⟪d', x'⟫_ℝ, norm_nonneg x']

/-- `orthoProj` annihilates scalar multiples of the direction vector when `‖d‖ = 1`. -/
@[simp]
theorem orthoProj_smul_self {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1) (t : ℝ) :
    orthoProj d (t • d) = 0 := by
  rw [orthoProj_def, inner_smul_right, real_inner_self_eq_norm_sq, hd, one_pow, mul_one, sub_self]

/-- `orthoProj` leaves vectors orthogonal to `d` unchanged. -/
theorem orthoProj_eq_self_of_inner_eq_zero {d u : EuclideanSpace ℝ (Fin 3)}
    (hdu : ⟪d, u⟫_ℝ = 0) : orthoProj d u = u := by
  rw [orthoProj_def, hdu, zero_smul, sub_zero]

/-- `orthoProj d` distributes over addition. -/
@[simp]
theorem orthoProj_add (d u v : EuclideanSpace ℝ (Fin 3)) :
    orthoProj d (u + v) = orthoProj d u + orthoProj d v := by
  simp only [orthoProj_def, inner_add_right, add_smul]; abel

/-- `orthoProj d` distributes over subtraction. -/
@[simp]
theorem orthoProj_sub (d u v : EuclideanSpace ℝ (Fin 3)) :
    orthoProj d (u - v) = orthoProj d u - orthoProj d v := by
  simp only [orthoProj_def, inner_sub_right, sub_smul]; abel

/-- `orthoProj d` commutes with scalar multiplication. -/
@[simp]
theorem orthoProj_smul (d : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    orthoProj d (c • u) = c • orthoProj d u := by
  simp only [orthoProj_def, inner_smul_right, smul_sub, smul_smul]

/-- `orthoProj d u` is orthogonal to `d` when `‖d‖ = 1`. -/
@[simp]
theorem inner_self_orthoProj {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) : ⟪d, orthoProj d u⟫_ℝ = 0 := by
  rw [orthoProj_def, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hd,
    one_pow, mul_one, sub_self]

/-- `orthoProj d u` is orthogonal to `d` on the left when `‖d‖ = 1`. -/
@[simp]
theorem inner_orthoProj_self_left {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) : ⟪orthoProj d u, d⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_orthoProj hd]

/-- `orthoProj d` is symmetric with respect to the Euclidean inner product. -/
theorem inner_orthoProj_left (d u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪orthoProj d u, v⟫_ℝ = ⟪u, orthoProj d v⟫_ℝ := by
  simp only [orthoProj_def, inner_sub_left, inner_sub_right, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  rw [real_inner_comm (x := d) (y := u), real_inner_comm (x := v) (y := d)]
  ring

/-- `orthoProj d` is idempotent when `‖d‖ = 1`. -/
@[simp]
theorem orthoProj_orthoProj {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) : orthoProj d (orthoProj d u) = orthoProj d u := by
  rw [orthoProj_def (u := orthoProj d u), inner_self_orthoProj hd, zero_smul, sub_zero]

/-- `⟪u, orthoProj d u⟫_ℝ = ‖orthoProj d u‖ ^ 2` when `‖d‖ = 1`. -/
theorem inner_orthoProj_self {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) : ⟪u, orthoProj d u⟫_ℝ = ‖orthoProj d u‖ ^ 2 := by
  calc ⟪u, orthoProj d u⟫_ℝ
      = ⟪u, orthoProj d (orthoProj d u)⟫_ℝ := by rw [orthoProj_orthoProj hd]
    _ = ⟪orthoProj d u, orthoProj d u⟫_ℝ := by rw [← inner_orthoProj_left]
    _ = ‖orthoProj d u‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Euclidean orthogonal decomposition `‖orthoProj d u‖ ^ 2 = ‖u‖ ^ 2 - ⟪d, u⟫_ℝ ^ 2`. -/
theorem norm_sq_orthoProj {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    ‖orthoProj d u‖ ^ 2 = ‖u‖ ^ 2 - ⟪d, u⟫_ℝ ^ 2 := by
  rw [← inner_orthoProj_self hd, orthoProj_def, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm (x := u) (y := d)]
  ring

/-- Pointwise bound `‖orthoProj d u‖ ^ 2 ≤ ‖u‖ ^ 2` when `‖d‖ = 1`. -/
theorem norm_sq_orthoProj_le {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (u : EuclideanSpace ℝ (Fin 3)) : ‖orthoProj d u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [norm_sq_orthoProj hd]; linarith [sq_nonneg ⟪d, u⟫_ℝ]

/-- Squared Euclidean distance from `p` to `{q + t • d | t : ℝ}` when `‖d‖ = 1`. -/
def lineSqDist (p q d : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖orthoProj d (p - q)‖ ^ 2

/-- Definitional unfolding of `lineSqDist`. -/
theorem lineSqDist_def (p q d : EuclideanSpace ℝ (Fin 3)) :
    lineSqDist p q d = ‖orthoProj d (p - q)‖ ^ 2 := rfl

/-- Pythagorean formula for `lineSqDist` when `‖d‖ = 1`. -/
theorem lineSqDist_eq_norm_sq_sub_inner_sq {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    lineSqDist p q d = ‖p - q‖ ^ 2 - ⟪d, p - q⟫_ℝ ^ 2 :=
  norm_sq_orthoProj hd (p - q)

/-- Projector quadratic form expression for `lineSqDist` when `‖d‖ = 1`. -/
theorem lineSqDist_eq_inner_orthoProj {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    lineSqDist p q d = ⟪p - q, orthoProj d (p - q)⟫_ℝ :=
  (inner_orthoProj_self hd (p - q)).symm

/-- Exact Pythagorean decomposition of squared distance to `q + t • d`. -/
theorem norm_sq_sub_add_smul {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (p q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ‖p - (q + t • d)‖ ^ 2 = lineSqDist p q d + (⟪d, p - q⟫_ℝ - t) ^ 2 := by
  have hvec : p - (q + t • d) = orthoProj d (p - q) + (⟪d, p - q⟫_ℝ - t) • d := by
    rw [orthoProj_def]; module
  rw [hvec, norm_add_sq_real, inner_smul_right, inner_orthoProj_self_left hd, mul_zero,
    mul_zero, add_zero, norm_smul, hd, mul_one, Real.norm_eq_abs, sq_abs, lineSqDist_def]

/-- `lineSqDist p q d` is the least squared distance from `p` to `{q + t • d | t : ℝ}`
when `‖d‖ = 1` (Appendix C). -/
theorem isLeast_lineSqDist {d : EuclideanSpace ℝ (Fin 3)} (hd : ‖d‖ = 1)
    (p q : EuclideanSpace ℝ (Fin 3)) :
    IsLeast {r : ℝ | ∃ t : ℝ, r = ‖p - (q + t • d)‖ ^ 2} (lineSqDist p q d) := by
  refine ⟨⟨⟪d, p - q⟫_ℝ, ?_⟩, ?_⟩
  · rw [norm_sq_sub_add_smul hd, sub_self, zero_pow two_ne_zero, add_zero]
  · rintro r ⟨t, rfl⟩
    rw [norm_sq_sub_add_smul hd]; exact le_add_of_nonneg_right (sq_nonneg _)

end CrossAndProjector

/-! ### 2. Appendix B: Shortest Distance Between Two Half-Lines -/

section HalfLineOptimization

/-- Squared distance between `(p₁ + t₁ • d₁)` and `(p₂ + t₂ • d₂)`. -/
def linePairSqDist (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : ℝ) : ℝ :=
  ‖(p₁ + t₁ • d₁) - (p₂ + t₂ • d₂)‖ ^ 2

/-- Definitional unfolding of `linePairSqDist`. -/
theorem linePairSqDist_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : ℝ) :
    linePairSqDist p₁ p₂ d₁ d₂ t₁ t₂ = ‖(p₁ + t₁ • d₁) - (p₂ + t₂ • d₂)‖ ^ 2 := rfl

/-- Unconstrained optimal parameter `t₁^*` (Eq. 40a, `main.tex:1566`). -/
def unconstrainedT1 (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -⟪d₁, orthoProj d₂ (p₁ - p₂)⟫_ℝ / (1 - ⟪d₁, d₂⟫_ℝ ^ 2)

/-- Definitional unfolding of `unconstrainedT1`. -/
theorem unconstrainedT1_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    unconstrainedT1 p₁ p₂ d₁ d₂ =
      -⟪d₁, orthoProj d₂ (p₁ - p₂)⟫_ℝ / (1 - ⟪d₁, d₂⟫_ℝ ^ 2) := rfl

/-- Unconstrained optimal parameter `t₂^*` (Eq. 40b, `main.tex:1567`). -/
def unconstrainedT2 (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪d₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ / (1 - ⟪d₁, d₂⟫_ℝ ^ 2)

/-- Definitional unfolding of `unconstrainedT2`. -/
theorem unconstrainedT2_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    unconstrainedT2 p₁ p₂ d₁ d₂ =
      ⟪d₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ / (1 - ⟪d₁, d₂⟫_ℝ ^ 2) := rfl

/-- Unit normal direction `n = (d₁ × d₂) / ‖d₁ × d₂‖` to two non-parallel lines. -/
def normalUnitDir (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖crossVec d₁ d₂‖⁻¹ • crossVec d₁ d₂

/-- Definitional unfolding of `normalUnitDir`. -/
theorem normalUnitDir_def (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    normalUnitDir d₁ d₂ = ‖crossVec d₁ d₂‖⁻¹ • crossVec d₁ d₂ := rfl

/-- `normalUnitDir d₁ d₂` has unit norm whenever `crossVec d₁ d₂ ≠ 0`. -/
theorem norm_normalUnitDir {d₁ d₂ : EuclideanSpace ℝ (Fin 3)} (hcr : crossVec d₁ d₂ ≠ 0) :
    ‖normalUnitDir d₁ d₂‖ = 1 := by
  rw [normalUnitDir_def, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hcr)]

/-- `normalUnitDir d₁ d₂` is orthogonal to `d₁`. -/
@[simp]
theorem inner_left_normalUnitDir (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪d₁, normalUnitDir d₁ d₂⟫_ℝ = 0 := by
  rw [normalUnitDir_def, inner_smul_right, inner_self_crossVec, mul_zero]

/-- `normalUnitDir d₁ d₂` is orthogonal to `d₂`. -/
@[simp]
theorem inner_right_normalUnitDir (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪d₂, normalUnitDir d₁ d₂⟫_ℝ = 0 := by
  rw [normalUnitDir_def, inner_smul_right, inner_crossVec_self, mul_zero]

/-- `normalUnitDir d₁ d₂` is orthogonal to `d₁` on the left. -/
@[simp]
theorem inner_normalUnitDir_left (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪normalUnitDir d₁ d₂, d₁⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_left_normalUnitDir]

/-- `normalUnitDir d₁ d₂` is orthogonal to `d₂` on the left. -/
@[simp]
theorem inner_normalUnitDir_right (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    ⟪normalUnitDir d₁ d₂, d₂⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_right_normalUnitDir]

/-- Projector `P_⊥(D) = I - (d₁ d₁ᵀ P_⊥(d₂) + d₂ d₂ᵀ P_⊥(d₁)) / (1 - (d₁ᵀ d₂)²)`
(`main.tex:1572`). -/
def spanOrthoProjMat (d₁ d₂ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - (1 - (d₁ ⬝ᵥ d₂) ^ 2)⁻¹ •
    (Matrix.vecMulVec d₁ d₁ * orthoProjMat d₂ +
      Matrix.vecMulVec d₂ d₂ * orthoProjMat d₁)

/-- Definitional unfolding of `spanOrthoProjMat`. -/
theorem spanOrthoProjMat_def (d₁ d₂ : Fin 3 → ℝ) :
    spanOrthoProjMat d₁ d₂ =
      1 - (1 - (d₁ ⬝ᵥ d₂) ^ 2)⁻¹ •
        (Matrix.vecMulVec d₁ d₁ * orthoProjMat d₂ +
          Matrix.vecMulVec d₂ d₂ * orthoProjMat d₁) := rfl

/-- Pure `ℝ³` Lagrange-expansion identity. -/
private theorem cross_norm_sq_smul_eq (u v x : Fin 3 → ℝ) :
    (u ⨯₃ v ⬝ᵥ u ⨯₃ v) • x =
      (u ⨯₃ v ⬝ᵥ x) • (u ⨯₃ v) +
        (v ⬝ᵥ v * (u ⬝ᵥ x) - u ⬝ᵥ v * (v ⬝ᵥ x)) • u +
        (u ⬝ᵥ u * (v ⬝ᵥ x) - u ⬝ᵥ v * (u ⬝ᵥ x)) • v := by
  have h1 := cross_cross_eq_smul_sub_smul (u ⨯₃ v) x (u ⨯₃ v)
  rw [cross_cross_eq_smul_sub_smul u v x, map_sub, LinearMap.sub_apply,
    map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
    cross_cross_eq_smul_sub_smul' v u v, cross_cross_eq_smul_sub_smul' u u v] at h1
  rw [dotProduct_comm x (u ⨯₃ v)] at h1
  have h2 : ((u ⨯₃ v) ⬝ᵥ (u ⨯₃ v)) • x =
      ((u ⨯₃ v) ⬝ᵥ x) • (u ⨯₃ v) +
        ((u ⬝ᵥ x) • ((v ⬝ᵥ v) • u - (u ⬝ᵥ v) • v) -
          (v ⬝ᵥ x) • ((u ⬝ᵥ v) • u - (u ⬝ᵥ u) • v)) := by
    rw [h1]; module
  ext i
  have h2i := congrArg (fun f : Fin 3 → ℝ ↦ f i) h2
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2i ⊢
  rw [h2i]; ring

/-- Residual vector `(p₁ + t₁^* d₁) - (p₂ + t₂^* d₂)` equals `⟪n, p₁ - p₂⟫_ℝ • n`
when `‖d₁‖ = 1`, `‖d₂‖ = 1`, and `crossVec d₁ d₂ ≠ 0`. -/
theorem sub_unconstrained_eq_normal_proj {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    (p₁ + unconstrainedT1 p₁ p₂ d₁ d₂ • d₁) - (p₂ + unconstrainedT2 p₁ p₂ d₁ d₂ • d₂) =
      ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ • normalUnitDir d₁ d₂ := by
  have hden_pos : 0 < 1 - ⟪d₁, d₂⟫_ℝ ^ 2 := by
    rw [← norm_sq_crossVec_of_unit hd₁ hd₂]; exact sq_pos_of_pos (norm_pos_iff.mpr hcr)
  have hden_ne : 1 - ⟪d₁, d₂⟫_ℝ ^ 2 ≠ 0 := hden_pos.ne'
  have hd₁_dot : d₁.ofLp ⬝ᵥ d₁.ofLp = 1 := by
    rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq, hd₁, one_pow]
  have hd₂_dot : d₂.ofLp ⬝ᵥ d₂.ofLp = 1 := by
    rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq, hd₂, one_pow]
  have hcr_dot : d₁.ofLp ⨯₃ d₂.ofLp ⬝ᵥ d₁.ofLp ⨯₃ d₂.ofLp = 1 - ⟪d₁, d₂⟫_ℝ ^ 2 := by
    change (crossVec d₁ d₂).ofLp ⬝ᵥ (crossVec d₁ d₂).ofLp = 1 - ⟪d₁, d₂⟫_ℝ ^ 2
    rw [← inner_eq_dotProduct, real_inner_self_eq_norm_sq, norm_sq_crossVec_of_unit hd₁ hd₂]
  have hexp := cross_norm_sq_smul_eq d₁.ofLp d₂.ofLp (p₁ - p₂).ofLp
  rw [hcr_dot, hd₁_dot, hd₂_dot, one_mul, one_mul] at hexp
  have hcomm : d₂.ofLp ⬝ᵥ d₁.ofLp = d₁.ofLp ⬝ᵥ d₂.ofLp := dotProduct_comm _ _
  have ht1 : ⟪d₁, orthoProj d₂ (p₁ - p₂)⟫_ℝ =
      d₁.ofLp ⬝ᵥ (p₁ - p₂).ofLp -
        d₁.ofLp ⬝ᵥ d₂.ofLp * (d₂.ofLp ⬝ᵥ (p₁ - p₂).ofLp) := by
    rw [orthoProj_def, inner_sub_right, inner_smul_right, inner_eq_dotProduct,
      inner_eq_dotProduct, inner_eq_dotProduct]; ring
  have ht2 : ⟪d₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ =
      d₂.ofLp ⬝ᵥ (p₁ - p₂).ofLp -
        d₁.ofLp ⬝ᵥ d₂.ofLp * (d₁.ofLp ⬝ᵥ (p₁ - p₂).ofLp) := by
    rw [orthoProj_def, inner_sub_right, inner_smul_right, inner_eq_dotProduct,
      inner_eq_dotProduct, inner_eq_dotProduct, hcomm]; ring
  have hn_sq : ‖crossVec d₁ d₂‖ ^ 2 = 1 - ⟪d₁, d₂⟫_ℝ ^ 2 :=
    norm_sq_crossVec_of_unit hd₁ hd₂
  ext i
  have hi := congrArg (fun f : Fin 3 → ℝ ↦ f i) hexp
  dsimp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
  have hc_dot : ⟪d₁, d₂⟫_ℝ = d₁.ofLp ⬝ᵥ d₂.ofLp := inner_eq_dotProduct d₁ d₂
  have hn_term : ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ * normalUnitDir d₁ d₂ i =
      ((d₁.ofLp ⨯₃ d₂.ofLp ⬝ᵥ (p₁ - p₂).ofLp) * (d₁.ofLp ⨯₃ d₂.ofLp) i) /
        (1 - ⟪d₁, d₂⟫_ℝ ^ 2) := by
    rw [normalUnitDir_def, inner_smul_left, RCLike.conj_to_real, inner_eq_dotProduct]
    change (‖crossVec d₁ d₂‖⁻¹ * (d₁.ofLp ⨯₃ d₂.ofLp ⬝ᵥ (p₁ - p₂).ofLp)) *
        (‖crossVec d₁ d₂‖⁻¹ * (d₁.ofLp ⨯₃ d₂.ofLp) i) = _
    have hinv_sq : ‖crossVec d₁ d₂‖⁻¹ * ‖crossVec d₁ d₂‖⁻¹ = (1 - ⟪d₁, d₂⟫_ℝ ^ 2)⁻¹ := by
      rw [← mul_inv, ← sq, hn_sq]
    calc (‖crossVec d₁ d₂‖⁻¹ * (d₁.ofLp ⨯₃ d₂.ofLp ⬝ᵥ (p₁ - p₂).ofLp)) *
          (‖crossVec d₁ d₂‖⁻¹ * (d₁.ofLp ⨯₃ d₂.ofLp) i)
        = (‖crossVec d₁ d₂‖⁻¹ * ‖crossVec d₁ d₂‖⁻¹) *
            ((d₁.ofLp ⨯₃ d₂.ofLp ⬝ᵥ (p₁ - p₂).ofLp) * (d₁.ofLp ⨯₃ d₂.ofLp) i) := by ring
      _ = ((d₁.ofLp ⨯₃ d₂.ofLp ⬝ᵥ (p₁ - p₂).ofLp) * (d₁.ofLp ⨯₃ d₂.ofLp) i) /
            (1 - ⟪d₁, d₂⟫_ℝ ^ 2) := by rw [hinv_sq, div_eq_inv_mul]
  change (p₁.ofLp i + unconstrainedT1 p₁ p₂ d₁ d₂ * d₁.ofLp i) -
      (p₂.ofLp i + unconstrainedT2 p₁ p₂ d₁ d₂ * d₂.ofLp i) =
    ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ * normalUnitDir d₁ d₂ i
  rw [hn_term, unconstrainedT1_def, unconstrainedT2_def, ht1, ht2, hc_dot]
  rw [hc_dot] at hi hden_ne
  change (1 - (d₁.ofLp ⬝ᵥ d₂.ofLp) ^ 2) * (p₁.ofLp i - p₂.ofLp i) = _ at hi
  field_simp [hden_ne]
  linarith

/-- Action of `(d dᵀ P_⊥(e))` on a vector `v`. -/
private theorem toLp_vecMulVec_mul_orthoProjMat (d e v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 ((Matrix.vecMulVec d.ofLp d.ofLp * orthoProjMat e.ofLp) *ᵥ v.ofLp) =
      ⟪d, orthoProj e v⟫_ℝ • d := by
  rw [← Matrix.mulVec_mulVec]
  ext i
  change (Matrix.vecMulVec d.ofLp d.ofLp *ᵥ (orthoProjMat e.ofLp *ᵥ v.ofLp)) i =
    ⟪d, orthoProj e v⟫_ℝ * d.ofLp i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply]
  calc ∑ j : Fin 3, d.ofLp i * d.ofLp j * (orthoProjMat e.ofLp *ᵥ v.ofLp) j
      = (∑ j : Fin 3, d.ofLp j * (orthoProjMat e.ofLp *ᵥ v.ofLp) j) * d.ofLp i := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ⟪d, orthoProj e v⟫_ℝ * d.ofLp i := by
          rw [← dotProduct, ← inner_eq_dotProduct d
            (WithLp.toLp 2 (orthoProjMat e.ofLp *ᵥ v.ofLp)), toLp_orthoProjMat_mulVec]

/-- Action of `spanOrthoProjMat d₁ d₂` on `p₁ - p₂` equals `⟪n, p₁ - p₂⟫_ℝ • n`
(`main.tex:1572`). -/
theorem toLp_spanOrthoProjMat_mulVec {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    WithLp.toLp 2 (spanOrthoProjMat d₁.ofLp d₂.ofLp *ᵥ (p₁ - p₂).ofLp) =
      ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ • normalUnitDir d₁ d₂ := by
  have hv1 := toLp_vecMulVec_mul_orthoProjMat d₁ d₂ (p₁ - p₂)
  have hv2 := toLp_vecMulVec_mul_orthoProjMat d₂ d₁ (p₁ - p₂)
  have hsp : WithLp.toLp 2 (spanOrthoProjMat d₁.ofLp d₂.ofLp *ᵥ (p₁ - p₂).ofLp) =
      (p₁ + unconstrainedT1 p₁ p₂ d₁ d₂ • d₁) -
        (p₂ + unconstrainedT2 p₁ p₂ d₁ d₂ • d₂) := by
    ext i
    have hi1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hv1
    have hi2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) hv2
    simp only [spanOrthoProjMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.add_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi1 hi2 ⊢
    rw [hi1, hi2, unconstrainedT1_def, unconstrainedT2_def, inner_eq_dotProduct d₁ d₂]
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hsp, sub_unconstrained_eq_normal_proj hd₁ hd₂ hcr]

/-- Projector norm-squared identity `‖P_⊥(D) p₁₂‖² = (nᵀ p₁₂)²` (`main.tex:1572`). -/
theorem norm_sq_spanOrthoProjMat_mulVec {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 (spanOrthoProjMat d₁.ofLp d₂.ofLp *ᵥ (p₁ - p₂).ofLp)‖ ^ 2 =
      ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ ^ 2 := by
  rw [toLp_spanOrthoProjMat_mulVec hd₁ hd₂ hcr, norm_smul, norm_normalUnitDir hcr,
    mul_one, Real.norm_eq_abs, sq_abs]

/-- Completion of squares for `linePairSqDist` around `(t₁^*, t₂^*)`. -/
theorem linePairSqDist_eq_normal_add {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : ℝ) :
    linePairSqDist p₁ p₂ d₁ d₂ t₁ t₂ =
      ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ ^ 2 +
        ‖(t₁ - unconstrainedT1 p₁ p₂ d₁ d₂) • d₁ -
          (t₂ - unconstrainedT2 p₁ p₂ d₁ d₂) • d₂‖ ^ 2 := by
  have hvec : (p₁ + t₁ • d₁) - (p₂ + t₂ • d₂) =
      ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ • normalUnitDir d₁ d₂ +
        ((t₁ - unconstrainedT1 p₁ p₂ d₁ d₂) • d₁ -
          (t₂ - unconstrainedT2 p₁ p₂ d₁ d₂) • d₂) := by
    rw [← sub_unconstrained_eq_normal_proj hd₁ hd₂ hcr p₁ p₂]; module
  have horth : ⟪⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ • normalUnitDir d₁ d₂,
      (t₁ - unconstrainedT1 p₁ p₂ d₁ d₂) • d₁ -
        (t₂ - unconstrainedT2 p₁ p₂ d₁ d₂) • d₂⟫_ℝ = 0 := by
    simp [inner_smul_left, inner_sub_right, inner_smul_right]
  rw [linePairSqDist_def, hvec, norm_add_sq_real, horth, mul_zero, add_zero,
    norm_smul, norm_normalUnitDir hcr, mul_one, Real.norm_eq_abs, sq_abs]

/-- Value of `linePairSqDist` at `(unconstrainedT1, unconstrainedT2)`. -/
theorem linePairSqDist_unconstrained {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    linePairSqDist p₁ p₂ d₁ d₂
        (unconstrainedT1 p₁ p₂ d₁ d₂) (unconstrainedT2 p₁ p₂ d₁ d₂) =
      ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ ^ 2 := by
  rw [linePairSqDist_eq_normal_add hd₁ hd₂ hcr]; simp

/-- Unconstrained global optimality of `(unconstrainedT1, unconstrainedT2)` (`main.tex:1570`). -/
theorem isLeast_linePairSqDist {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    IsLeast {r : ℝ | ∃ t₁ t₂ : ℝ, r = linePairSqDist p₁ p₂ d₁ d₂ t₁ t₂}
      (⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ ^ 2) := by
  refine ⟨⟨unconstrainedT1 p₁ p₂ d₁ d₂, unconstrainedT2 p₁ p₂ d₁ d₂,
    (linePairSqDist_unconstrained hd₁ hd₂ hcr p₁ p₂).symm⟩, ?_⟩
  rintro r ⟨t₁, t₂, rfl⟩
  rw [linePairSqDist_eq_normal_add hd₁ hd₂ hcr]; exact le_add_of_nonneg_right (sq_nonneg _)

/-- Linear independence helper for non-parallel unit vectors `d₁, d₂`. -/
private theorem eq_zero_of_smul_sub_smul_eq_zero {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0) {u₁ u₂ : ℝ}
    (h : u₁ • d₁ - u₂ • d₂ = 0) : u₁ = 0 ∧ u₂ = 0 := by
  have h1 : ⟪d₁, u₁ • d₁ - u₂ • d₂⟫_ℝ = 0 := by rw [h, inner_zero_right]
  have h2 : ⟪d₂, u₁ • d₁ - u₂ • d₂⟫_ℝ = 0 := by rw [h, inner_zero_right]
  have hsym : ⟪d₂, d₁⟫_ℝ = ⟪d₁, d₂⟫_ℝ := real_inner_comm _ _
  rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hd₁,
    one_pow, mul_one] at h1
  rw [inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hd₂,
    one_pow, mul_one, hsym] at h2
  have hlt := (crossVec_ne_zero_iff_abs_inner_lt_one hd₁ hd₂).mp hcr
  have hcsq : ⟪d₁, d₂⟫_ℝ ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ⟪d₁, d₂⟫_ℝ]
  have hne : 1 - ⟪d₁, d₂⟫_ℝ ^ 2 ≠ 0 := by linarith
  have hu1 : (1 - ⟪d₁, d₂⟫_ℝ ^ 2) * u₁ = 0 := by linear_combination h1 - ⟪d₁, d₂⟫_ℝ * h2
  have hu2 : (1 - ⟪d₁, d₂⟫_ℝ ^ 2) * u₂ = 0 := by linear_combination ⟪d₁, d₂⟫_ℝ * h1 - h2
  exact ⟨(mul_eq_zero.mp hu1).resolve_left hne, (mul_eq_zero.mp hu2).resolve_left hne⟩

/-- Uniqueness of the unconstrained minimizer `(unconstrainedT1, unconstrainedT2)`. -/
theorem eq_unconstrained_of_linePairSqDist_eq {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    {p₁ p₂ : EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : ℝ}
    (heq : linePairSqDist p₁ p₂ d₁ d₂ t₁ t₂ = ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ ^ 2) :
    t₁ = unconstrainedT1 p₁ p₂ d₁ d₂ ∧ t₂ = unconstrainedT2 p₁ p₂ d₁ d₂ := by
  rw [linePairSqDist_eq_normal_add hd₁ hd₂ hcr] at heq
  have hnorm : ‖(t₁ - unconstrainedT1 p₁ p₂ d₁ d₂) • d₁ -
      (t₂ - unconstrainedT2 p₁ p₂ d₁ d₂) • d₂‖ = 0 :=
    sq_eq_zero_iff.mp (by linarith)
  have hvec := eq_zero_of_smul_sub_smul_eq_zero hd₁ hd₂ hcr (norm_eq_zero.mp hnorm)
  exact ⟨sub_eq_zero.mp hvec.1, sub_eq_zero.mp hvec.2⟩

/-- Auxiliary parameter `ť₁ = -d₁ᵀ p₁₂` (`main.tex:1575`). -/
def boundaryT1Check (p₁ p₂ d₁ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -⟪d₁, p₁ - p₂⟫_ℝ

/-- Definitional unfolding of `boundaryT1Check`. -/
theorem boundaryT1Check_def (p₁ p₂ d₁ : EuclideanSpace ℝ (Fin 3)) :
    boundaryT1Check p₁ p₂ d₁ = -⟪d₁, p₁ - p₂⟫_ℝ := rfl

/-- Auxiliary parameter `ť₂ = d₂ᵀ p₁₂` (`main.tex:1576`). -/
def boundaryT2Check (p₁ p₂ d₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪d₂, p₁ - p₂⟫_ℝ

/-- Definitional unfolding of `boundaryT2Check`. -/
theorem boundaryT2Check_def (p₁ p₂ d₂ : EuclideanSpace ℝ (Fin 3)) :
    boundaryT2Check p₁ p₂ d₂ = ⟪d₂, p₁ - p₂⟫_ℝ := rfl

/-- Dual multiplier `λ̌₁ = d₁ᵀ P_⊥(d₂) p₁₂` (`main.tex:1577`). -/
def dualLambda1Check (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪d₁, orthoProj d₂ (p₁ - p₂)⟫_ℝ

/-- Definitional unfolding of `dualLambda1Check`. -/
theorem dualLambda1Check_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    dualLambda1Check p₁ p₂ d₁ d₂ = ⟪d₁, orthoProj d₂ (p₁ - p₂)⟫_ℝ := rfl

/-- Dual multiplier `λ̌₂ = -d₂ᵀ P_⊥(d₁) p₁₂` (`main.tex:1578`). -/
def dualLambda2Check (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -⟪d₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ

/-- Definitional unfolding of `dualLambda2Check`. -/
theorem dualLambda2Check_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    dualLambda2Check p₁ p₂ d₁ d₂ = -⟪d₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ := rfl

/-- Squared boundary distance `δ̌₁² = p₁₂ᵀ P_⊥(d₁) p₁₂` (`main.tex:1581`). -/
def boundaryDelta1CheckSq (p₁ p₂ d₁ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪p₁ - p₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ

/-- Definitional unfolding of `boundaryDelta1CheckSq`. -/
theorem boundaryDelta1CheckSq_def (p₁ p₂ d₁ : EuclideanSpace ℝ (Fin 3)) :
    boundaryDelta1CheckSq p₁ p₂ d₁ = ⟪p₁ - p₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ := rfl

/-- Squared boundary distance `δ̌₂² = p₁₂ᵀ P_⊥(d₂) p₁₂` (repaired from `main.tex:1582`). -/
def boundaryDelta2CheckSq (p₁ p₂ d₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪p₁ - p₂, orthoProj d₂ (p₁ - p₂)⟫_ℝ

/-- Definitional unfolding of `boundaryDelta2CheckSq`. -/
theorem boundaryDelta2CheckSq_def (p₁ p₂ d₂ : EuclideanSpace ℝ (Fin 3)) :
    boundaryDelta2CheckSq p₁ p₂ d₂ = ⟪p₁ - p₂, orthoProj d₂ (p₁ - p₂)⟫_ℝ := rfl

/-- Literal source formula for `δ̌₂²` in `main.tex:1582`, which writes `P_⊥(d₁)` instead of
`P_⊥(d₂)` (cf. `boundaryDelta2CheckSq`). -/
def errataCheckDelta2Wrong (p₁ p₂ d₁ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪p₁ - p₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ

/-- Definitional unfolding of `errataCheckDelta2Wrong`. -/
theorem errataCheckDelta2Wrong_def (p₁ p₂ d₁ : EuclideanSpace ℝ (Fin 3)) :
    errataCheckDelta2Wrong p₁ p₂ d₁ = ⟪p₁ - p₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ := rfl

/-- `errataCheckDelta2Wrong` coincides with `boundaryDelta1CheckSq`. -/
theorem errataCheckDelta2Wrong_eq_boundaryDelta1CheckSq (p₁ p₂ d₁ : EuclideanSpace ℝ (Fin 3)) :
    errataCheckDelta2Wrong p₁ p₂ d₁ = boundaryDelta1CheckSq p₁ p₂ d₁ := rfl

/-- When `‖d₁‖ = 1`, `boundaryDelta1CheckSq p₁ p₂ d₁ = ‖orthoProj d₁ (p₁ - p₂)‖ ^ 2`. -/
theorem boundaryDelta1CheckSq_eq_norm_sq {d₁ : EuclideanSpace ℝ (Fin 3)} (hd₁ : ‖d₁‖ = 1)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    boundaryDelta1CheckSq p₁ p₂ d₁ = ‖orthoProj d₁ (p₁ - p₂)‖ ^ 2 :=
  inner_orthoProj_self hd₁ (p₁ - p₂)

/-- When `‖d₂‖ = 1`, `boundaryDelta2CheckSq p₁ p₂ d₂ = ‖orthoProj d₂ (p₁ - p₂)‖ ^ 2`. -/
theorem boundaryDelta2CheckSq_eq_norm_sq {d₂ : EuclideanSpace ℝ (Fin 3)} (hd₂ : ‖d₂‖ = 1)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    boundaryDelta2CheckSq p₁ p₂ d₂ = ‖orthoProj d₂ (p₁ - p₂)‖ ^ 2 :=
  inner_orthoProj_self hd₂ (p₁ - p₂)

/-- Non-negativity of `boundaryDelta1CheckSq` when `‖d₁‖ = 1`. -/
theorem boundaryDelta1CheckSq_nonneg {d₁ : EuclideanSpace ℝ (Fin 3)} (hd₁ : ‖d₁‖ = 1)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ boundaryDelta1CheckSq p₁ p₂ d₁ := by
  rw [boundaryDelta1CheckSq_eq_norm_sq hd₁]; exact sq_nonneg _

/-- Non-negativity of `boundaryDelta2CheckSq` when `‖d₂‖ = 1`. -/
theorem boundaryDelta2CheckSq_nonneg {d₂ : EuclideanSpace ℝ (Fin 3)} (hd₂ : ‖d₂‖ = 1)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) : 0 ≤ boundaryDelta2CheckSq p₁ p₂ d₂ := by
  rw [boundaryDelta2CheckSq_eq_norm_sq hd₂]; exact sq_nonneg _

/-- Squared shortest distance between half-lines `p₁ + t₁ d₁` (`t₁ ≥ 0`) and
`p₂ + t₂ d₂` (`t₂ ≥ 0`), using non-strict (`0 ≤ ·`) KKT guards (Appendix B, Eq. 19). -/
def halfLineDistSq (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical
  exact if crossVec d₁ d₂ ≠ 0 ∧
      0 ≤ unconstrainedT1 p₁ p₂ d₁ d₂ ∧ 0 ≤ unconstrainedT2 p₁ p₂ d₁ d₂ then
    ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ ^ 2
  else if 0 ≤ boundaryT1Check p₁ p₂ d₁ ∧ 0 ≤ dualLambda2Check p₁ p₂ d₁ d₂ then
    boundaryDelta1CheckSq p₁ p₂ d₁
  else if 0 ≤ boundaryT2Check p₁ p₂ d₂ ∧ 0 ≤ dualLambda1Check p₁ p₂ d₁ d₂ then
    boundaryDelta2CheckSq p₁ p₂ d₂
  else
    ‖p₁ - p₂‖ ^ 2

/-- Definitional unfolding of `halfLineDistSq`. -/
theorem halfLineDistSq_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    halfLineDistSq p₁ p₂ d₁ d₂ = by
      classical
      exact if crossVec d₁ d₂ ≠ 0 ∧
          0 ≤ unconstrainedT1 p₁ p₂ d₁ d₂ ∧ 0 ≤ unconstrainedT2 p₁ p₂ d₁ d₂ then
        ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ ^ 2
      else if 0 ≤ boundaryT1Check p₁ p₂ d₁ ∧ 0 ≤ dualLambda2Check p₁ p₂ d₁ d₂ then
        boundaryDelta1CheckSq p₁ p₂ d₁
      else if 0 ≤ boundaryT2Check p₁ p₂ d₂ ∧ 0 ≤ dualLambda1Check p₁ p₂ d₁ d₂ then
        boundaryDelta2CheckSq p₁ p₂ d₂
      else
        ‖p₁ - p₂‖ ^ 2 := by
  classical
  rfl

/-- Shortest Euclidean distance between half-lines `p₁ + t₁ d₁` (`t₁ ≥ 0`) and
`p₂ + t₂ d₂` (`t₂ ≥ 0`). -/
def halfLineDist (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (halfLineDistSq p₁ p₂ d₁ d₂)

/-- Definitional unfolding of `halfLineDist`. -/
theorem halfLineDist_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    halfLineDist p₁ p₂ d₁ d₂ = Real.sqrt (halfLineDistSq p₁ p₂ d₁ d₂) := rfl

/-- Non-negativity of `halfLineDistSq` for unit directions. -/
theorem halfLineDistSq_nonneg {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ halfLineDistSq p₁ p₂ d₁ d₂ := by
  classical
  rw [halfLineDistSq_def]
  split_ifs
  · exact sq_nonneg _
  · exact boundaryDelta1CheckSq_nonneg hd₁ p₁ p₂
  · exact boundaryDelta2CheckSq_nonneg hd₂ p₁ p₂
  · exact sq_nonneg _

/-- Non-negativity of `halfLineDist`. -/
theorem halfLineDist_nonneg (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ halfLineDist p₁ p₂ d₁ d₂ := Real.sqrt_nonneg _

/-- Boundary-1 quadratic expansion of `linePairSqDist` around `(ť₁, 0)`. -/
private theorem linePairSqDist_eq_boundary1_add {d₁ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (p₁ p₂ d₂ : EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : ℝ) :
    linePairSqDist p₁ p₂ d₁ d₂ t₁ t₂ =
      boundaryDelta1CheckSq p₁ p₂ d₁ +
        ‖(t₁ - boundaryT1Check p₁ p₂ d₁) • d₁ - t₂ • d₂‖ ^ 2 +
        2 * t₂ * dualLambda2Check p₁ p₂ d₁ d₂ := by
  have hvec : (p₁ + t₁ • d₁) - (p₂ + t₂ • d₂) =
      orthoProj d₁ (p₁ - p₂) + ((t₁ - boundaryT1Check p₁ p₂ d₁) • d₁ - t₂ • d₂) := by
    rw [orthoProj_def, boundaryT1Check_def]; module
  have horth : ⟪orthoProj d₁ (p₁ - p₂),
      (t₁ - boundaryT1Check p₁ p₂ d₁) • d₁ - t₂ • d₂⟫_ℝ =
      t₂ * dualLambda2Check p₁ p₂ d₁ d₂ := by
    have hsym : ⟪orthoProj d₁ (p₁ - p₂), d₂⟫_ℝ = ⟪d₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ :=
      real_inner_comm _ _
    rw [inner_sub_right, inner_smul_right, inner_smul_right,
      inner_orthoProj_self_left hd₁, mul_zero, zero_sub, hsym, dualLambda2Check_def]
    ring
  rw [linePairSqDist_def, hvec, norm_add_sq_real, horth, boundaryDelta1CheckSq_eq_norm_sq hd₁]
  ring

/-- Boundary-2 quadratic expansion of `linePairSqDist` around `(0, ť₂)`. -/
private theorem linePairSqDist_eq_boundary2_add {d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₂ : ‖d₂‖ = 1) (p₁ p₂ d₁ : EuclideanSpace ℝ (Fin 3)) (t₁ t₂ : ℝ) :
    linePairSqDist p₁ p₂ d₁ d₂ t₁ t₂ =
      boundaryDelta2CheckSq p₁ p₂ d₂ +
        ‖t₁ • d₁ - (t₂ - boundaryT2Check p₁ p₂ d₂) • d₂‖ ^ 2 +
        2 * t₁ * dualLambda1Check p₁ p₂ d₁ d₂ := by
  have hvec : (p₁ + t₁ • d₁) - (p₂ + t₂ • d₂) =
      orthoProj d₂ (p₁ - p₂) + (t₁ • d₁ - (t₂ - boundaryT2Check p₁ p₂ d₂) • d₂) := by
    rw [orthoProj_def, boundaryT2Check_def]; module
  have horth : ⟪orthoProj d₂ (p₁ - p₂),
      t₁ • d₁ - (t₂ - boundaryT2Check p₁ p₂ d₂) • d₂⟫_ℝ =
      t₁ * dualLambda1Check p₁ p₂ d₁ d₂ := by
    have hsym : ⟪orthoProj d₂ (p₁ - p₂), d₁⟫_ℝ = ⟪d₁, orthoProj d₂ (p₁ - p₂)⟫_ℝ :=
      real_inner_comm _ _
    rw [inner_sub_right, inner_smul_right, inner_smul_right,
      inner_orthoProj_self_left hd₂, mul_zero, sub_zero, hsym, dualLambda1Check_def]
  rw [linePairSqDist_def, hvec, norm_add_sq_real, horth, boundaryDelta2CheckSq_eq_norm_sq hd₂]
  ring

/-- Origin quadratic expansion of `linePairSqDist` around `(0, 0)`. -/
private theorem linePairSqDist_eq_origin_add (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3))
    (t₁ t₂ : ℝ) :
    linePairSqDist p₁ p₂ d₁ d₂ t₁ t₂ =
      ‖p₁ - p₂‖ ^ 2 + ‖t₁ • d₁ - t₂ • d₂‖ ^ 2 +
        2 * t₁ * (-boundaryT1Check p₁ p₂ d₁) +
        2 * t₂ * (-boundaryT2Check p₁ p₂ d₂) := by
  have hvec : (p₁ + t₁ • d₁) - (p₂ + t₂ • d₂) = (p₁ - p₂) + (t₁ • d₁ - t₂ • d₂) := by module
  have hcross : ⟪p₁ - p₂, t₁ • d₁ - t₂ • d₂⟫_ℝ =
      t₁ * (-boundaryT1Check p₁ p₂ d₁) + t₂ * (-boundaryT2Check p₁ p₂ d₂) := by
    have hs1 : ⟪p₁ - p₂, d₁⟫_ℝ = ⟪d₁, p₁ - p₂⟫_ℝ := real_inner_comm _ _
    have hs2 : ⟪p₁ - p₂, d₂⟫_ℝ = ⟪d₂, p₁ - p₂⟫_ℝ := real_inner_comm _ _
    rw [inner_sub_right, inner_smul_right, inner_smul_right, hs1, hs2,
      boundaryT1Check_def, boundaryT2Check_def]
    ring
  rw [linePairSqDist_def, hvec, norm_add_sq_real, hcross]; ring

/-- Relation between `ť₁, ť₂` and `t₁^*, t₂^*` in the non-parallel case. -/
private theorem check_eq_unconstrained_sub_mul (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3))
    (hden : 1 - ⟪d₁, d₂⟫_ℝ ^ 2 ≠ 0) :
    boundaryT1Check p₁ p₂ d₁ =
      unconstrainedT1 p₁ p₂ d₁ d₂ - ⟪d₁, d₂⟫_ℝ * unconstrainedT2 p₁ p₂ d₁ d₂ ∧
    boundaryT2Check p₁ p₂ d₂ =
      unconstrainedT2 p₁ p₂ d₁ d₂ - ⟪d₁, d₂⟫_ℝ * unconstrainedT1 p₁ p₂ d₁ d₂ ∧
    dualLambda1Check p₁ p₂ d₁ d₂ =
      -(1 - ⟪d₁, d₂⟫_ℝ ^ 2) * unconstrainedT1 p₁ p₂ d₁ d₂ ∧
    dualLambda2Check p₁ p₂ d₁ d₂ =
      -(1 - ⟪d₁, d₂⟫_ℝ ^ 2) * unconstrainedT2 p₁ p₂ d₁ d₂ := by
  have h1 : dualLambda1Check p₁ p₂ d₁ d₂ =
      ⟪d₁, p₁ - p₂⟫_ℝ - ⟪d₁, d₂⟫_ℝ * ⟪d₂, p₁ - p₂⟫_ℝ := by
    rw [dualLambda1Check_def, orthoProj_def, inner_sub_right, inner_smul_right]; ring
  have h2 : dualLambda2Check p₁ p₂ d₁ d₂ =
      -(⟪d₂, p₁ - p₂⟫_ℝ - ⟪d₁, d₂⟫_ℝ * ⟪d₁, p₁ - p₂⟫_ℝ) := by
    have hsym : ⟪d₂, d₁⟫_ℝ = ⟪d₁, d₂⟫_ℝ := real_inner_comm _ _
    rw [dualLambda2Check_def, orthoProj_def, inner_sub_right, inner_smul_right, hsym]; ring
  have hl2' : ⟪d₂, orthoProj d₁ (p₁ - p₂)⟫_ℝ = -dualLambda2Check p₁ p₂ d₁ d₂ := by
    rw [dualLambda2Check_def, neg_neg]
  rw [unconstrainedT1_def, unconstrainedT2_def, boundaryT1Check_def, boundaryT2Check_def,
    ← dualLambda1Check_def p₁ p₂ d₁ d₂, hl2', h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hden] <;> ring

/-- Symmetry helper for Case 4 of KKT optimality: if `|c| < 1` and neither Case 1, Case 2, nor
Case 3 holds, then `u₁ ≤ 0` when `u₁ = x₁ - c * x₂` and `u₂ = x₂ - c * x₁` and
`¬(0 ≤ x₁ ∧ 0 ≤ x₂)`, `¬(0 ≤ u₁ ∧ 0 ≤ -(1 - c²) * x₂)`, `¬(0 ≤ u₂ ∧ 0 ≤ -(1 - c²) * x₁)`. -/
private lemma kkt_check_nonpos_of_cases {c x₁ x₂ : ℝ} (hc : c ^ 2 < 1)
    (h1 : ¬(0 ≤ x₁ ∧ 0 ≤ x₂)) (h2 : ¬(0 ≤ x₁ - c * x₂ ∧ 0 ≤ -(1 - c ^ 2) * x₂))
    (h3 : ¬(0 ≤ x₂ - c * x₁ ∧ 0 ≤ -(1 - c ^ 2) * x₁)) :
    x₁ - c * x₂ ≤ 0 := by
  by_contra hpos
  have hu1 : 0 < x₁ - c * x₂ := lt_of_not_ge hpos
  have hden : 0 < 1 - c ^ 2 := by linarith
  have hx2_pos : 0 < x₂ := by
    have : -(1 - c ^ 2) * x₂ < 0 := lt_of_not_ge fun hle ↦ h2 ⟨hu1.le, hle⟩
    nlinarith
  have hx1_neg : x₁ < 0 := lt_of_not_ge fun hle ↦ h1 ⟨hle, hx2_pos.le⟩
  have hl1_pos : 0 < -(1 - c ^ 2) * x₁ := by nlinarith
  have hu2_neg : x₂ - c * x₁ < 0 := lt_of_not_ge fun hle ↦ h3 ⟨hle, hl1_pos.le⟩
  have hc1 : c * x₂ < x₁ := by linarith
  have hc2 : x₂ < c * x₁ := by linarith
  have hc_neg : c < 0 := by nlinarith
  have hstep1 : c * x₁ < c * (c * x₂) := mul_lt_mul_of_neg_left hc1 hc_neg
  have hstep2 : c * (c * x₂) < 1 * x₂ := by
    have : c ^ 2 * x₂ < 1 * x₂ := mul_lt_mul_of_pos_right hc hx2_pos
    linarith
  linarith

/-- **Main Appendix B KKT theorem**: `halfLineDistSq` is the exact minimum squared distance
between the half-lines `p₁ + t₁ d₁` (`t₁ ≥ 0`) and `p₂ + t₂ d₂` (`t₂ ≥ 0`) for any unit
directions `d₁, d₂`. -/
theorem isLeast_halfLineDistSq {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    IsLeast {r : ℝ | ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧
        r = linePairSqDist p₁ p₂ d₁ d₂ t₁ t₂}
      (halfLineDistSq p₁ p₂ d₁ d₂) := by
  classical
  rw [halfLineDistSq_def]
  split_ifs with h1 h2 h3
  · refine ⟨⟨unconstrainedT1 p₁ p₂ d₁ d₂, h1.2.1, unconstrainedT2 p₁ p₂ d₁ d₂, h1.2.2,
      (linePairSqDist_unconstrained hd₁ hd₂ h1.1 p₁ p₂).symm⟩, ?_⟩
    rintro r ⟨t₁, _, t₂, _, rfl⟩
    rw [linePairSqDist_eq_normal_add hd₁ hd₂ h1.1]; exact le_add_of_nonneg_right (sq_nonneg _)
  · refine ⟨⟨boundaryT1Check p₁ p₂ d₁, h2.1, 0, le_rfl, ?_⟩, ?_⟩
    · rw [linePairSqDist_eq_boundary1_add hd₁]; simp
    · rintro r ⟨t₁, _, t₂, ht₂, rfl⟩
      rw [linePairSqDist_eq_boundary1_add hd₁]
      have hpos : 0 ≤ 2 * t₂ * dualLambda2Check p₁ p₂ d₁ d₂ :=
        mul_nonneg (mul_nonneg zero_le_two ht₂) h2.2
      linarith [sq_nonneg ‖(t₁ - boundaryT1Check p₁ p₂ d₁) • d₁ - t₂ • d₂‖]
  · refine ⟨⟨0, le_rfl, boundaryT2Check p₁ p₂ d₂, h3.1, ?_⟩, ?_⟩
    · rw [linePairSqDist_eq_boundary2_add hd₂]; simp
    · rintro r ⟨t₁, ht₁, t₂, _, rfl⟩
      rw [linePairSqDist_eq_boundary2_add hd₂]
      have hpos : 0 ≤ 2 * t₁ * dualLambda1Check p₁ p₂ d₁ d₂ :=
        mul_nonneg (mul_nonneg zero_le_two ht₁) h3.2
      linarith [sq_nonneg ‖t₁ • d₁ - (t₂ - boundaryT2Check p₁ p₂ d₂) • d₂‖]
  · have hchecks : boundaryT1Check p₁ p₂ d₁ ≤ 0 ∧ boundaryT2Check p₁ p₂ d₂ ≤ 0 := by
      by_cases hcr : crossVec d₁ d₂ = 0
      · have hsq0 : 1 - ⟪d₁, d₂⟫_ℝ ^ 2 = 0 := by
          rw [← norm_sq_crossVec_of_unit hd₁ hd₂, hcr, norm_zero, zero_pow two_ne_zero]
        rcases sq_eq_one_iff.mp (by linarith : ⟪d₁, d₂⟫_ℝ ^ 2 = 1) with hc | hc
        · have hd_eq : d₂ = d₁ := by
            have hsym : ⟪d₂, d₁⟫_ℝ = ⟪d₁, d₂⟫_ℝ := real_inner_comm _ _
            rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, hd₁, hd₂,
              hsym, hc]
            norm_num
          have hl1 : dualLambda1Check p₁ p₂ d₁ d₂ = 0 := by
            rw [dualLambda1Check_def, hd_eq, inner_self_orthoProj hd₁]
          have hl2 : dualLambda2Check p₁ p₂ d₁ d₂ = 0 := by
            rw [dualLambda2Check_def, hd_eq, inner_self_orthoProj hd₁, neg_zero]
          have ht12 : boundaryT1Check p₁ p₂ d₁ = -boundaryT2Check p₁ p₂ d₂ := by
            rw [boundaryT1Check_def, boundaryT2Check_def, hd_eq]
          have ht1_lt : boundaryT1Check p₁ p₂ d₁ < 0 :=
            lt_of_not_ge fun hge ↦ h2 ⟨hge, hl2.ge⟩
          have ht2_lt : boundaryT2Check p₁ p₂ d₂ < 0 :=
            lt_of_not_ge fun hge ↦ h3 ⟨hge, hl1.ge⟩
          linarith
        · have hd_eq : d₂ = -d₁ := by
            rw [← add_eq_zero_iff_eq_neg, add_comm, ← norm_eq_zero, ← sq_eq_zero_iff,
              norm_add_sq_real, hd₁, hd₂, hc]
            norm_num
          have hl2 : dualLambda2Check p₁ p₂ d₁ d₂ = 0 := by
            rw [dualLambda2Check_def, hd_eq, inner_neg_left, inner_self_orthoProj hd₁,
              neg_zero, neg_zero]
          have ht1_lt : boundaryT1Check p₁ p₂ d₁ < 0 :=
            lt_of_not_ge fun hge ↦ h2 ⟨hge, hl2.ge⟩
          have ht2_eq : boundaryT2Check p₁ p₂ d₂ = boundaryT1Check p₁ p₂ d₁ := by
            rw [boundaryT2Check_def, boundaryT1Check_def, hd_eq, inner_neg_left]
          exact ⟨ht1_lt.le, ht2_eq ▸ ht1_lt.le⟩
      · have hlt := (crossVec_ne_zero_iff_abs_inner_lt_one hd₁ hd₂).mp hcr
        have hcsq : ⟪d₁, d₂⟫_ℝ ^ 2 < 1 := by
          rw [← sq_abs]; nlinarith [abs_nonneg ⟪d₁, d₂⟫_ℝ]
        have hden : 0 < 1 - ⟪d₁, d₂⟫_ℝ ^ 2 := by linarith
        obtain ⟨ht1c, ht2c, hl1c, hl2c⟩ := check_eq_unconstrained_sub_mul p₁ p₂ d₁ d₂ hden.ne'
        have h1' : ¬(0 ≤ unconstrainedT1 p₁ p₂ d₁ d₂ ∧ 0 ≤ unconstrainedT2 p₁ p₂ d₁ d₂) :=
          fun h ↦ h1 ⟨hcr, h⟩
        simp only [ht1c, ht2c, hl1c, hl2c] at h2 h3 ⊢
        refine ⟨kkt_check_nonpos_of_cases hcsq h1' h2 h3, ?_⟩
        refine kkt_check_nonpos_of_cases hcsq (fun h ↦ h1' ⟨h.2, h.1⟩) h3 h2
    refine ⟨⟨0, le_rfl, 0, le_rfl, by simp [linePairSqDist_def]⟩, ?_⟩
    rintro r ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    rw [linePairSqDist_eq_origin_add]
    have hterm1 : 0 ≤ 2 * t₁ * (-boundaryT1Check p₁ p₂ d₁) :=
      mul_nonneg (mul_nonneg zero_le_two ht₁) (neg_nonneg.mpr hchecks.1)
    have hterm2 : 0 ≤ 2 * t₂ * (-boundaryT2Check p₁ p₂ d₂) :=
      mul_nonneg (mul_nonneg zero_le_two ht₂) (neg_nonneg.mpr hchecks.2)
    linarith [sq_nonneg ‖t₁ • d₁ - t₂ • d₂‖]

/-- `halfLineDist` is the exact minimum Euclidean distance between the two half-lines. -/
theorem isLeast_halfLineDist {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    IsLeast {r : ℝ | ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧
        r = ‖(p₁ + t₁ • d₁) - (p₂ + t₂ • d₂)‖}
      (halfLineDist p₁ p₂ d₁ d₂) := by
  have hsq := isLeast_halfLineDistSq hd₁ hd₂ p₁ p₂
  rcases hsq.1 with ⟨t₁, ht₁, t₂, ht₂, hmem⟩
  refine ⟨⟨t₁, ht₁, t₂, ht₂, ?_⟩, ?_⟩
  · rw [halfLineDist_def, hmem, linePairSqDist_def, Real.sqrt_sq (norm_nonneg _)]
  · rintro r ⟨s₁, hs₁, s₂, hs₂, rfl⟩
    rw [halfLineDist_def, ← Real.sqrt_sq (norm_nonneg ((p₁ + s₁ • d₁) - (p₂ + s₂ • d₂)))]
    exact Real.sqrt_le_sqrt (hsq.2 ⟨s₁, hs₁, s₂, hs₂, rfl⟩)

/-- Two half-lines have zero shortest distance iff they intersect. -/
theorem halfLineDist_eq_zero_iff_intersect {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    halfLineDist p₁ p₂ d₁ d₂ = 0 ↔
      ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ t₂ : ℝ, 0 ≤ t₂ ∧ p₁ + t₁ • d₁ = p₂ + t₂ • d₂ := by
  have h := isLeast_halfLineDist hd₁ hd₂ p₁ p₂
  constructor
  · intro hzero
    rcases h.1 with ⟨t₁, ht₁, t₂, ht₂, hmem⟩
    rw [hzero, eq_comm, norm_eq_zero, sub_eq_zero] at hmem
    exact ⟨t₁, ht₁, t₂, ht₂, hmem⟩
  · rintro ⟨t₁, ht₁, t₂, ht₂, hinter⟩
    have hle : halfLineDist p₁ p₂ d₁ d₂ ≤ 0 :=
      h.2 ⟨t₁, ht₁, t₂, ht₂, by rw [hinter, sub_self, norm_zero]⟩
    exact le_antisymm hle (halfLineDist_nonneg p₁ p₂ d₁ d₂)

end HalfLineOptimization

/-! ### 3. Appendix C: Closest Point `A⁻¹ b` to Skew Lines -/

section SkewLinesClosestPoint

/-- Matrix `A = P_⊥(d₁) + P_⊥(d₂)` of the normal equations (Eq. 21, `main.tex:718`,
Appendix C `main.tex:1586`). -/
def skewLinesMatrix (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  orthoProjMat d₁.ofLp + orthoProjMat d₂.ofLp

/-- Definitional unfolding of `skewLinesMatrix`. -/
theorem skewLinesMatrix_def (d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    skewLinesMatrix d₁ d₂ = orthoProjMat d₁.ofLp + orthoProjMat d₂.ofLp := rfl

/-- Right-hand side `b = P_⊥(d₁) p₁ + P_⊥(d₂) p₂` of the normal equations (Eq. 22,
`main.tex:719–720`, Appendix C `main.tex:1586`). -/
def skewLinesRHS (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  orthoProjMat d₁.ofLp *ᵥ p₁.ofLp + orthoProjMat d₂.ofLp *ᵥ p₂.ofLp

/-- Definitional unfolding of `skewLinesRHS`. -/
theorem skewLinesRHS_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    skewLinesRHS p₁ p₂ d₁ d₂ =
      orthoProjMat d₁.ofLp *ᵥ p₁.ofLp + orthoProjMat d₂.ofLp *ᵥ p₂.ofLp := rfl

/-- Closest point `p₀ = A⁻¹ b` to two skew lines in a least-squares sense (Eq. 20,
`main.tex:717`, Appendix C `main.tex:1586`). -/
def skewLinesClosestPoint (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((skewLinesMatrix d₁ d₂)⁻¹ *ᵥ skewLinesRHS p₁ p₂ d₁ d₂)

/-- Definitional unfolding of `skewLinesClosestPoint`. -/
theorem skewLinesClosestPoint_def (p₁ p₂ d₁ d₂ : EuclideanSpace ℝ (Fin 3)) :
    skewLinesClosestPoint p₁ p₂ d₁ d₂ =
      WithLp.toLp 2 ((skewLinesMatrix d₁ d₂)⁻¹ *ᵥ skewLinesRHS p₁ p₂ d₁ d₂) := rfl

/-- Quadratic form of `skewLinesMatrix d₁ d₂` equals
`‖orthoProj d₁ v‖ ^ 2 + ‖orthoProj d₂ v‖ ^ 2` for unit directions `d₁, d₂`. -/
theorem dotProduct_skewLinesMatrix_mulVec {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (v : EuclideanSpace ℝ (Fin 3)) :
    v.ofLp ⬝ᵥ (skewLinesMatrix d₁ d₂ *ᵥ v.ofLp) =
      ‖orthoProj d₁ v‖ ^ 2 + ‖orthoProj d₂ v‖ ^ 2 := by
  rw [skewLinesMatrix_def, Matrix.add_mulVec, dotProduct_add]
  have hterm (d : EuclideanSpace ℝ (Fin 3)) (hd : ‖d‖ = 1) :
      v.ofLp ⬝ᵥ (orthoProjMat d.ofLp *ᵥ v.ofLp) = ‖orthoProj d v‖ ^ 2 := by
    rw [← inner_eq_dotProduct v (WithLp.toLp 2 (orthoProjMat d.ofLp *ᵥ v.ofLp)),
      toLp_orthoProjMat_mulVec, inner_orthoProj_self hd]
  rw [hterm d₁ hd₁, hterm d₂ hd₂]

/-- `skewLinesMatrix d₁ d₂` is positive definite when `‖d₁‖ = 1`, `‖d₂‖ = 1`, and
`crossVec d₁ d₂ ≠ 0`. -/
theorem posDef_skewLinesMatrix {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0) :
    (skewLinesMatrix d₁ d₂).PosDef := by
  have hsymm : (skewLinesMatrix d₁ d₂).IsHermitian :=
    (isHermitian_orthoProjMat d₁.ofLp).add (isHermitian_orthoProjMat d₂.ofLp)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun x hx ↦ ?_
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 :=
    fun hv0 ↦ hx (by ext i; exact congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u i) hv0)
  rw [star_trivial]
  change v.ofLp ⬝ᵥ (skewLinesMatrix d₁ d₂ *ᵥ v.ofLp) > 0
  rw [dotProduct_skewLinesMatrix_mulVec hd₁ hd₂]
  refine lt_of_le_of_ne (by positivity) ?_
  intro heq
  have hp1 : orthoProj d₁ v = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    linarith [sq_nonneg ‖orthoProj d₁ v‖, sq_nonneg ‖orthoProj d₂ v‖]
  have hp2 : orthoProj d₂ v = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff]
    linarith [sq_nonneg ‖orthoProj d₁ v‖, sq_nonneg ‖orthoProj d₂ v‖]
  have hv1 : v = ⟪d₁, v⟫_ℝ • d₁ := sub_eq_zero.mp hp1
  have hv2 : v = ⟪d₂, v⟫_ℝ • d₂ := sub_eq_zero.mp hp2
  have ⟨hc1, _⟩ := eq_zero_of_smul_sub_smul_eq_zero hd₁ hd₂ hcr
    (show ⟪d₁, v⟫_ℝ • d₁ - ⟪d₂, v⟫_ℝ • d₂ = 0 by rw [← hv1, ← hv2, sub_self])
  exact hv_ne (by rw [hv1, hc1, zero_smul])

/-- `skewLinesMatrix d₁ d₂` is invertible whenever `‖d₁‖ = 1`, `‖d₂‖ = 1`, and
`crossVec d₁ d₂ ≠ 0`. -/
theorem isUnit_skewLinesMatrix {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0) :
    IsUnit (skewLinesMatrix d₁ d₂) :=
  (posDef_skewLinesMatrix hd₁ hd₂ hcr).isUnit

/-- The closest point `q = A⁻¹ b` satisfies the normal equation `A q = b`. -/
theorem skewLinesMatrix_mulVec_closestPoint {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    skewLinesMatrix d₁ d₂ *ᵥ (skewLinesClosestPoint p₁ p₂ d₁ d₂).ofLp =
      skewLinesRHS p₁ p₂ d₁ d₂ := by
  have hdet : IsUnit (skewLinesMatrix d₁ d₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_skewLinesMatrix hd₁ hd₂ hcr)
  change skewLinesMatrix d₁ d₂ *ᵥ ((skewLinesMatrix d₁ d₂)⁻¹ *ᵥ skewLinesRHS p₁ p₂ d₁ d₂) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Normal equation `A q = b` expressed directly in terms of `orthoProj`. -/
theorem orthoProj_add_eq_zero_iff_mulVec_eq (p₁ p₂ d₁ d₂ q : EuclideanSpace ℝ (Fin 3)) :
    orthoProj d₁ (q - p₁) + orthoProj d₂ (q - p₂) = 0 ↔
      skewLinesMatrix d₁ d₂ *ᵥ q.ofLp = skewLinesRHS p₁ p₂ d₁ d₂ := by
  have hlhs : WithLp.toLp 2 (skewLinesMatrix d₁ d₂ *ᵥ q.ofLp) =
      orthoProj d₁ q + orthoProj d₂ q := by
    rw [skewLinesMatrix_def, Matrix.add_mulVec]
    ext i
    exact congrArg₂ (· + ·)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (toLp_orthoProjMat_mulVec d₁ q))
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (toLp_orthoProjMat_mulVec d₂ q))
  have hrhs : WithLp.toLp 2 (skewLinesRHS p₁ p₂ d₁ d₂) = orthoProj d₁ p₁ + orthoProj d₂ p₂ := by
    rw [skewLinesRHS_def]
    ext i
    exact congrArg₂ (· + ·)
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (toLp_orthoProjMat_mulVec d₁ p₁))
      (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) (toLp_orthoProjMat_mulVec d₂ p₂))
  have heq : orthoProj d₁ (q - p₁) + orthoProj d₂ (q - p₂) =
      (orthoProj d₁ q + orthoProj d₂ q) - (orthoProj d₁ p₁ + orthoProj d₂ p₂) := by
    simp only [orthoProj_sub]; abel
  rw [heq, sub_eq_zero, ← hlhs, ← hrhs]
  exact ⟨fun h ↦ by ext i; exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h,
    fun h ↦ by rw [h]⟩

/-- Exact Taylor expansion of `p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂` around `p₀`. -/
theorem sum_lineSqDist_sub_eq {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (p₁ p₂ p₀ p : EuclideanSpace ℝ (Fin 3)) :
    (lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂) -
        (lineSqDist p₀ p₁ d₁ + lineSqDist p₀ p₂ d₂) =
      ⟪(2 : ℝ) • (orthoProj d₁ (p₀ - p₁) + orthoProj d₂ (p₀ - p₂)), p - p₀⟫_ℝ +
        (‖orthoProj d₁ (p - p₀)‖ ^ 2 + ‖orthoProj d₂ (p - p₀)‖ ^ 2) := by
  have hterm (p_i d_i : EuclideanSpace ℝ (Fin 3)) (hdi : ‖d_i‖ = 1) :
      lineSqDist p p_i d_i - lineSqDist p₀ p_i d_i =
        2 * ⟪orthoProj d_i (p₀ - p_i), p - p₀⟫_ℝ + ‖orthoProj d_i (p - p₀)‖ ^ 2 := by
    have hsplit : orthoProj d_i (p - p_i) = orthoProj d_i (p₀ - p_i) + orthoProj d_i (p - p₀) := by
      have : p - p_i = (p₀ - p_i) + (p - p₀) := by abel
      rw [this, orthoProj_add]
    rw [lineSqDist_def, lineSqDist_def, hsplit, norm_add_sq_real, inner_orthoProj_left,
      orthoProj_orthoProj hdi, ← inner_orthoProj_left]
    ring
  have h1 := hterm p₁ d₁ hd₁
  have h2 := hterm p₂ d₂ hd₂
  rw [inner_smul_left, RCLike.conj_to_real, inner_add_left]
  linarith

/-- Gradient of `p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂` at `p₀` (Appendix C). -/
theorem hasGradientAt_sum_lineSqDist {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (p₁ p₂ p₀ : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (fun p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂)
      ((2 : ℝ) • (orthoProj d₁ (p₀ - p₁) + orthoProj d₂ (p₀ - p₂))) p₀ := by
  rw [hasGradientAt_iff_tendsto]
  have hbound : ∀ p : EuclideanSpace ℝ (Fin 3),
      ‖p - p₀‖⁻¹ *
        ‖(lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂) -
          (lineSqDist p₀ p₁ d₁ + lineSqDist p₀ p₂ d₂) -
          ⟪(2 : ℝ) • (orthoProj d₁ (p₀ - p₁) + orthoProj d₂ (p₀ - p₂)), p - p₀⟫_ℝ‖ ≤
      2 * ‖p - p₀‖ := by
    intro p
    rw [sum_lineSqDist_sub_eq hd₁ hd₂, add_sub_cancel_left,
      Real.norm_of_nonneg (by positivity)]
    have h1 := norm_sq_orthoProj_le hd₁ (p - p₀)
    have h2 := norm_sq_orthoProj_le hd₂ (p - p₀)
    by_cases hp : p - p₀ = 0
    · simp [hp]
    · have hpos : 0 < ‖p - p₀‖ := norm_pos_iff.mpr hp
      calc ‖p - p₀‖⁻¹ * (‖orthoProj d₁ (p - p₀)‖ ^ 2 + ‖orthoProj d₂ (p - p₀)‖ ^ 2)
          ≤ ‖p - p₀‖⁻¹ * (‖p - p₀‖ ^ 2 + ‖p - p₀‖ ^ 2) := by gcongr
        _ = 2 * ‖p - p₀‖ := by field_simp [hpos.ne']; ring
  have hsub : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin 3) ↦ p - p₀)
      (nhds p₀) (nhds (p₀ - p₀)) :=
    (continuous_id.sub continuous_const).continuousAt.tendsto
  rw [sub_self] at hsub
  have htend_rhs : Filter.Tendsto (fun p : EuclideanSpace ℝ (Fin 3) ↦ 2 * ‖p - p₀‖)
      (nhds p₀) (nhds 0) := by
    simpa using hsub.norm.const_mul 2
  exact squeeze_zero (fun p ↦ mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))
    hbound htend_rhs

/-- The gradient of `p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂` vanishes uniquely at
`skewLinesClosestPoint p₁ p₂ d₁ d₂`. -/
theorem gradient_sum_lineSqDist_eq_zero_iff {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ p₀ : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂) p₀ = 0 ↔
      p₀ = skewLinesClosestPoint p₁ p₂ d₁ d₂ := by
  rw [(hasGradientAt_sum_lineSqDist hd₁ hd₂ p₁ p₂ p₀).gradient]
  have h2 : (2 : ℝ) • (orthoProj d₁ (p₀ - p₁) + orthoProj d₂ (p₀ - p₂)) = 0 ↔
      orthoProj d₁ (p₀ - p₁) + orthoProj d₂ (p₀ - p₂) = 0 :=
    smul_eq_zero_iff_right two_ne_zero
  rw [h2, orthoProj_add_eq_zero_iff_mulVec_eq]
  have hdet : IsUnit (skewLinesMatrix d₁ d₂).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_skewLinesMatrix hd₁ hd₂ hcr)
  constructor
  · intro hm
    rw [skewLinesClosestPoint_def]
    ext i
    have hinv := congrArg (fun x : Fin 3 → ℝ ↦ ((skewLinesMatrix d₁ d₂)⁻¹ *ᵥ x) i) hm
    dsimp only at hinv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
  · rintro rfl
    exact skewLinesMatrix_mulVec_closestPoint hd₁ hd₂ hcr p₁ p₂

/-- `skewLinesClosestPoint p₁ p₂ d₁ d₂` minimizes `p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂`
over all `p ∈ ℝ³`. -/
theorem isLeast_sum_lineSqDist_skewLinesClosestPoint {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    IsLeast {r : ℝ | ∃ p : EuclideanSpace ℝ (Fin 3),
        r = lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂}
      (lineSqDist (skewLinesClosestPoint p₁ p₂ d₁ d₂) p₁ d₁ +
        lineSqDist (skewLinesClosestPoint p₁ p₂ d₁ d₂) p₂ d₂) := by
  refine ⟨⟨skewLinesClosestPoint p₁ p₂ d₁ d₂, rfl⟩, ?_⟩
  rintro r ⟨p, rfl⟩
  have hgrad := (orthoProj_add_eq_zero_iff_mulVec_eq p₁ p₂ d₁ d₂
    (skewLinesClosestPoint p₁ p₂ d₁ d₂)).mpr
    (skewLinesMatrix_mulVec_closestPoint hd₁ hd₂ hcr p₁ p₂)
  have hdiff := sum_lineSqDist_sub_eq hd₁ hd₂ p₁ p₂ (skewLinesClosestPoint p₁ p₂ d₁ d₂) p
  rw [hgrad, smul_zero, inner_zero_left, zero_add] at hdiff
  linarith [sq_nonneg ‖orthoProj d₁ (p - skewLinesClosestPoint p₁ p₂ d₁ d₂)‖,
    sq_nonneg ‖orthoProj d₂ (p - skewLinesClosestPoint p₁ p₂ d₁ d₂)‖]

/-- Uniqueness of the global minimizer of `p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂`. -/
theorem eq_skewLinesClosestPoint_of_sum_lineSqDist_eq {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    {p₁ p₂ p : EuclideanSpace ℝ (Fin 3)}
    (heq : lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂ =
      lineSqDist (skewLinesClosestPoint p₁ p₂ d₁ d₂) p₁ d₁ +
        lineSqDist (skewLinesClosestPoint p₁ p₂ d₁ d₂) p₂ d₂) :
    p = skewLinesClosestPoint p₁ p₂ d₁ d₂ := by
  set q := skewLinesClosestPoint p₁ p₂ d₁ d₂
  have hgrad := (orthoProj_add_eq_zero_iff_mulVec_eq p₁ p₂ d₁ d₂ q).mpr
    (skewLinesMatrix_mulVec_closestPoint hd₁ hd₂ hcr p₁ p₂)
  have hdiff := sum_lineSqDist_sub_eq hd₁ hd₂ p₁ p₂ q p
  rw [heq, sub_self, hgrad, smul_zero, inner_zero_left, zero_add] at hdiff
  have hquad : (p - q).ofLp ⬝ᵥ (skewLinesMatrix d₁ d₂ *ᵥ (p - q).ofLp) = 0 := by
    rw [dotProduct_skewLinesMatrix_mulVec hd₁ hd₂, ← hdiff]
  by_contra hne
  have hv_ne : (p - q).ofLp ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by ext i; exact congrFun h0 i))
  have hpos := (posDef_skewLinesMatrix hd₁ hd₂ hcr).dotProduct_mulVec_pos hv_ne
  rw [star_trivial] at hpos; linarith

/-- If two non-parallel lines intersect at `q = p₁ + t₁ • d₁ = p₂ + t₂ • d₂`, then
`skewLinesClosestPoint p₁ p₂ d₁ d₂ = q`. -/
theorem skewLinesClosestPoint_eq_of_intersect {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    {p₁ p₂ q : EuclideanSpace ℝ (Fin 3)} {t₁ t₂ : ℝ}
    (hq₁ : q = p₁ + t₁ • d₁) (hq₂ : q = p₂ + t₂ • d₂) :
    skewLinesClosestPoint p₁ p₂ d₁ d₂ = q := by
  have hsum : orthoProj d₁ (q - p₁) + orthoProj d₂ (q - p₂) = 0 := by
    nth_rw 1 [hq₁]
    rw [add_sub_cancel_left, orthoProj_smul_self hd₁,
      hq₂, add_sub_cancel_left, orthoProj_smul_self hd₂, add_zero]
  have hgrad : gradient (fun p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂) q = 0 := by
    rw [(hasGradientAt_sum_lineSqDist hd₁ hd₂ p₁ p₂ q).gradient, hsum, smul_zero]
  exact ((gradient_sum_lineSqDist_eq_zero_iff hd₁ hd₂ hcr p₁ p₂ q).mp hgrad).symm

/-- `skewLinesClosestPoint p₁ p₂ d₁ d₂` equals the midpoint of the unconstrained closest pair
`(p₁ + t₁^* d₁)` and `(p₂ + t₂^* d₂)` on the two lines. -/
theorem skewLinesClosestPoint_eq_midpoint {d₁ d₂ : EuclideanSpace ℝ (Fin 3)}
    (hd₁ : ‖d₁‖ = 1) (hd₂ : ‖d₂‖ = 1) (hcr : crossVec d₁ d₂ ≠ 0)
    (p₁ p₂ : EuclideanSpace ℝ (Fin 3)) :
    skewLinesClosestPoint p₁ p₂ d₁ d₂ =
      (1 / 2 : ℝ) •
        ((p₁ + unconstrainedT1 p₁ p₂ d₁ d₂ • d₁) +
          (p₂ + unconstrainedT2 p₁ p₂ d₁ d₂ • d₂)) := by
  set q₁ := p₁ + unconstrainedT1 p₁ p₂ d₁ d₂ • d₁
  set q₂ := p₂ + unconstrainedT2 p₁ p₂ d₁ d₂ • d₂
  set m := (1 / 2 : ℝ) • (q₁ + q₂)
  have hres : q₁ - q₂ = ⟪normalUnitDir d₁ d₂, p₁ - p₂⟫_ℝ • normalUnitDir d₁ d₂ :=
    sub_unconstrained_eq_normal_proj hd₁ hd₂ hcr p₁ p₂
  have hm1 : m - p₁ = unconstrainedT1 p₁ p₂ d₁ d₂ • d₁ + (1 / 2 : ℝ) • (q₂ - q₁) := by
    simp only [m, q₁]; module
  have hm2 : m - p₂ = unconstrainedT2 p₁ p₂ d₁ d₂ • d₂ + (1 / 2 : ℝ) • (q₁ - q₂) := by
    simp only [m, q₂]; module
  have h1 : orthoProj d₁ (m - p₁) = (1 / 2 : ℝ) • (q₂ - q₁) := by
    rw [hm1, orthoProj_add, orthoProj_smul_self hd₁, zero_add]
    refine orthoProj_eq_self_of_inner_eq_zero ?_
    have : q₂ - q₁ = -(q₁ - q₂) := by abel
    rw [this, inner_smul_right, inner_neg_right, hres, inner_smul_right,
      inner_left_normalUnitDir, mul_zero, neg_zero, mul_zero]
  have h2 : orthoProj d₂ (m - p₂) = (1 / 2 : ℝ) • (q₁ - q₂) := by
    rw [hm2, orthoProj_add, orthoProj_smul_self hd₂, zero_add]
    refine orthoProj_eq_self_of_inner_eq_zero ?_
    rw [inner_smul_right, hres, inner_smul_right, inner_right_normalUnitDir, mul_zero, mul_zero]
  have hsum : orthoProj d₁ (m - p₁) + orthoProj d₂ (m - p₂) = 0 := by rw [h1, h2]; module
  have hgrad : gradient (fun p ↦ lineSqDist p p₁ d₁ + lineSqDist p p₂ d₂) m = 0 := by
    rw [(hasGradientAt_sum_lineSqDist hd₁ hd₂ p₁ p₂ m).gradient, hsum, smul_zero]
  exact ((gradient_sum_lineSqDist_eq_zero_iff hd₁ hd₂ hcr p₁ p₂ m).mp hgrad).symm

end SkewLinesClosestPoint

end

end Papers.arxiv_2204_05189
