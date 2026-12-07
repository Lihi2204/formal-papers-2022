module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Nadeem, Sebastian A. Nugroho,
   Ahmad F. Taha, "Dynamic State Estimation of Nonlinear Differential Algebraic Equation Models
   of Power Networks", arXiv:2206.07623 (v1), https://arxiv.org/abs/2206.07623. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Descriptor Lyapunov Parametrization and LMI Dissipation Calculus

Euclidean norm-to-dot-product identities, positive-definite quadratic coercion bounds, block
congruence equivalence for the descriptor Lyapunov parametrization `P = X * Z + Z_perpT * Y`,
and the quadratic $\mathcal{S}$-procedure dissipation inequality used in the $H_\infty$
nonlinear differential-algebraic equation (NDAE) observer proof.

## Main declarations

- `euclideanNorm`, `euclideanNorm_sq_eq_dotProduct`, `abs_dotProduct_le_euclideanNorm`,
  `mulVec_euclideanNorm_le`: Euclidean `ℓ₂` norm identities and operator-norm bounds for `n → ℝ`.
- `posDef_exists_quadratic_bounds`, `neg_posDef_exists_coercive`: uniform positive quadratic
  bounds derived from `TauCeti.exists_uniform_quadratic_bounds`.
- `DescriptorDecomposition`, `DescriptorDecomposition.perpT`,
  `canonicalDescriptorDecomposition`: structural decomposition `M * Z * N = fromBlocks 1 0 0 0`
  and orthogonal complement `Z_perpT = Mᵀ * fromRows 0 1` (`Zᵀ * Z_perpT = 0`, `Z_perpTᵀ * Z = 0`).
- `DescriptorDecomposition.descriptor_lyapunov_symm_posSemidef`,
  `DescriptorDecomposition.dotProduct_Z_transpose_mul_P_pos_bound`,
  `DescriptorDecomposition.abs_dotProduct_P_mulVec_le`: Step `(b)` elimination of
  `Zᵀ * P = Pᵀ * Z ≥ 0` and algebraic-coordinate domination estimates.
- `observerLMI`, `observerNLMI`, `observerNLMI_dist_eq`, `observerLMI_eq_observerNLMI`,
  `observerNLMI_quadratic_identity`, `sProcedure_lmi_dissipation`: $H_\infty$ LMI matrix block
  definitions and pointwise $\mathcal{S}$-lemma dissipation inequality.

## Source correspondence

Corresponds to the matrix inequality transformations and $\mathcal{S}$-lemma step in the proof
of `Theorem 1` (`arxiv_final.tex:353-487`, Eq. `(15)` at `arxiv_final.tex:340`) of
`arXiv:2206.07623v1`.

## Formalization notes

In `arxiv_final.tex:351` and `arxiv_final.tex:485`, the paper writes `Z^{\perp\top}` with
dimensions `n_a × n` (and `n × n`) and `Z^{\perp\top} Z = 0`, whereas `X Z + Z^{\perp\top} Y`
with `Y ∈ ℝ^{n_a × n}` requires `Z_perpT` of shape `n × n_a` satisfying `Zᵀ * Z_perpT = 0` and
`Z_perpTᵀ * Z = 0`. Moreover, `IsUnit P` is required for the gain recovery `L = (Pᵀ)⁻¹ * Rᵀ`
to satisfy `Pᵀ * L = Rᵀ`.
-/

public section

namespace Papers.arxiv_2206_07623

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace

section EuclideanNormBridge

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Euclidean `ℓ₂` norm of a real finite-dimensional coordinate vector `v : n → ℝ`, defined
canonically via `EuclideanSpace ℝ n` (`WithLp.toLp 2 v`). -/
noncomputable def euclideanNorm (v : n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖

/-- Definitional unfolding of `euclideanNorm`. -/
theorem euclideanNorm_def (v : n → ℝ) :
    euclideanNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ n)‖ := by rfl

/-- Nonnegativity of `euclideanNorm`. -/
theorem euclideanNorm_nonneg (v : n → ℝ) : 0 ≤ euclideanNorm v :=
  norm_nonneg _

/-- `euclideanNorm 0 = 0`. -/
@[simp]
theorem euclideanNorm_zero : euclideanNorm (0 : n → ℝ) = 0 := by
  simp [euclideanNorm]

/-- `euclideanNorm v = 0 ↔ v = 0`. -/
@[simp]
theorem euclideanNorm_eq_zero_iff {v : n → ℝ} : euclideanNorm v = 0 ↔ v = 0 := by
  rw [euclideanNorm, norm_eq_zero]
  constructor
  · intro h
    ext i
    exact congrArg (fun x : EuclideanSpace ℝ n ↦ x.ofLp i) h
  · intro h
    subst h
    rfl

/-- `euclideanNorm` is positive for nonzero vectors. -/
theorem euclideanNorm_pos_of_ne_zero {v : n → ℝ} (hv : v ≠ 0) : 0 < euclideanNorm v :=
  lt_of_le_of_ne (euclideanNorm_nonneg v) (Ne.symm (mt euclideanNorm_eq_zero_iff.mp hv))

/-- Squared Euclidean norm equals the dot product `v ⬝ᵥ v`. -/
theorem euclideanNorm_sq_eq_dotProduct (v : n → ℝ) :
    euclideanNorm v ^ 2 = v ⬝ᵥ v := by
  rw [euclideanNorm, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Real.norm_eq_abs, sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_mul_abs_self]

/-- Euclidean norm of a sum-indexed vector decomposes orthogonally by Pythagoras. -/
theorem euclideanNorm_sumElim_sq (u : m → ℝ) (v : n → ℝ) :
    euclideanNorm (Sum.elim u v) ^ 2 = euclideanNorm u ^ 2 + euclideanNorm v ^ 2 := by
  rw [euclideanNorm_sq_eq_dotProduct, euclideanNorm_sq_eq_dotProduct,
    euclideanNorm_sq_eq_dotProduct]
  simp [dotProduct, Fintype.sum_sum_type]

/-- Euclidean norm of the first component is bounded by the norm of the sum-indexed vector. -/
theorem euclideanNorm_comp_inl_le (v : m ⊕ n → ℝ) :
    euclideanNorm (v ∘ Sum.inl) ≤ euclideanNorm v := by
  have hsq : euclideanNorm (v ∘ Sum.inl) ^ 2 ≤ euclideanNorm v ^ 2 := by
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    conv_rhs => rw [hv, euclideanNorm_sumElim_sq]
    linarith [sq_nonneg (euclideanNorm (v ∘ Sum.inr))]
  nlinarith [euclideanNorm_nonneg (v ∘ Sum.inl), euclideanNorm_nonneg v]

/-- Euclidean norm of the second component is bounded by the norm of the sum-indexed vector. -/
theorem euclideanNorm_comp_inr_le (v : m ⊕ n → ℝ) :
    euclideanNorm (v ∘ Sum.inr) ≤ euclideanNorm v := by
  have hsq : euclideanNorm (v ∘ Sum.inr) ^ 2 ≤ euclideanNorm v ^ 2 := by
    have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      ext (i | j) <;> rfl
    conv_rhs => rw [hv, euclideanNorm_sumElim_sq]
    linarith [sq_nonneg (euclideanNorm (v ∘ Sum.inl))]
  nlinarith [euclideanNorm_nonneg (v ∘ Sum.inr), euclideanNorm_nonneg v]

/-- Cauchy–Schwarz inequality for `u ⬝ᵥ v`. -/
theorem abs_dotProduct_le_euclideanNorm (u v : n → ℝ) :
    |u ⬝ᵥ v| ≤ euclideanNorm u * euclideanNorm v := by
  classical
  have hinner : u ⬝ᵥ v = ⟪(WithLp.toLp 2 u : EuclideanSpace ℝ n),
      (WithLp.toLp 2 v : EuclideanSpace ℝ n)⟫_ℝ := by
    simp [dotProduct, PiLp.inner_apply, mul_comm]
  rw [hinner]
  exact abs_real_inner_le_norm _ _

/-- Action of a matrix `M` on a vector `v` in Euclidean `ℓ₂` norm via `‖M‖`. -/
theorem mulVec_euclideanNorm_le [DecidableEq n] (M : Matrix m n ℝ) (v : n → ℝ) :
    euclideanNorm (M *ᵥ v) ≤ ‖M‖ * euclideanNorm v := by
  classical
  have hact : (WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ m) =
      M.toEuclideanLin (WithLp.toLp 2 v) := by
    ext i
    simp [Matrix.toEuclideanLin]
  rw [euclideanNorm, hact, euclideanNorm]
  exact M.l2_opNorm_mulVec _

/-- Triangle inequality for `euclideanNorm`. -/
theorem euclideanNorm_add_le (u v : n → ℝ) :
    euclideanNorm (u + v) ≤ euclideanNorm u + euclideanNorm v :=
  norm_add_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Subadditivity for `euclideanNorm (u - v)`. -/
theorem euclideanNorm_sub_le (u v : n → ℝ) :
    euclideanNorm (u - v) ≤ euclideanNorm u + euclideanNorm v :=
  norm_sub_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)

/-- Scaling for `euclideanNorm`. -/
theorem euclideanNorm_smul (c : ℝ) (v : n → ℝ) :
    euclideanNorm (c • v) = |c| * euclideanNorm v := by
  simpa [euclideanNorm, Real.norm_eq_abs] using norm_smul c (WithLp.toLp 2 v : EuclideanSpace ℝ n)

private lemma dotProduct_transpose_mul_mulVec {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
    (A : Matrix a b ℝ) (B : Matrix a c ℝ) (u : b → ℝ) (v : c → ℝ) :
    u ⬝ᵥ (Aᵀ * B) *ᵥ v = (A *ᵥ u) ⬝ᵥ (B *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

end EuclideanNormBridge

section QuadraticBounds

variable {n : Type*} [Fintype n]

/-- A real positive definite matrix `P` satisfies uniform positive lower and upper quadratic
bounds `a * euclideanNorm x ^ 2 ≤ x ⬝ᵥ P *ᵥ x ≤ b * euclideanNorm x ^ 2` with `0 < a` and
`0 < b`. -/
theorem posDef_exists_quadratic_bounds {P : Matrix n n ℝ} (hP : P.PosDef) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x : n → ℝ,
      a * euclideanNorm x ^ 2 ≤ x ⬝ᵥ P *ᵥ x ∧ x ⬝ᵥ P *ᵥ x ≤ b * euclideanNorm x ^ 2 := by
  classical
  obtain ⟨a, b, ha, hb, hquad⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (fun _ : Unit ↦ P) continuous_const (fun _ ↦ hP)
  refine ⟨a, b, ha, hb, fun x ↦ ?_⟩
  have hx := hquad () (WithLp.toLp 2 x)
  have hqf : P.toQuadraticForm' (WithLp.toLp 2 x) = x ⬝ᵥ P *ᵥ x := by
    simp [Matrix.toQuadraticForm'_apply]
  rw [hqf] at hx
  exact hx

/-- If `(-M).PosDef`, there exists `δ > 0` such that `v ⬝ᵥ M *ᵥ v ≤ -δ * euclideanNorm v ^ 2`
for every vector `v`. -/
theorem neg_posDef_exists_coercive {M : Matrix n n ℝ} (hM : (-M).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : n → ℝ, v ⬝ᵥ M *ᵥ v ≤ -δ * euclideanNorm v ^ 2 := by
  obtain ⟨δ, _, hδ, _, hquad⟩ := posDef_exists_quadratic_bounds hM
  refine ⟨δ, hδ, fun v ↦ ?_⟩
  have hv := (hquad v).1
  rw [neg_mulVec, dotProduct_neg] at hv
  linarith

end QuadraticBounds

section DescriptorCongruence

/-- Structural decomposition of a singular descriptor matrix `Z` of rank `|n_d|` via invertible
transformations `M` and `N`: `M * Z * N = fromBlocks 1 0 0 0`. Its associated orthogonal
complement matrix `Z_perpT := Mᵀ * fromRows 0 1` satisfies `Zᵀ * Z_perpT = 0` and
`Z_perpTᵀ * Z = 0`. -/
structure DescriptorDecomposition (n_d n_a : Type*) [Fintype n_d] [Fintype n_a]
    [DecidableEq n_d] [DecidableEq n_a] where
  /-- Descriptor matrix `Z`. -/
  Z : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ
  /-- Left invertible transformation `M`. -/
  M : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ
  /-- Right invertible transformation `N`. -/
  N : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ
  /-- Invertibility of `M`. -/
  hM : IsUnit M
  /-- Invertibility of `N`. -/
  hN : IsUnit N
  /-- Normalized block form `M * Z * N = fromBlocks 1 0 0 0`. -/
  hMZN : M * Z * N = fromBlocks (1 : Matrix n_d n_d ℝ) 0 0 (0 : Matrix n_a n_a ℝ)

/-- Canonical right orthogonal complement `Z_perpT = Mᵀ * fromRows 0 1` of shape
`(n_d ⊕ n_a) × n_a`. -/
noncomputable def DescriptorDecomposition.perpT {n_d n_a : Type*} [Fintype n_d] [Fintype n_a]
    [DecidableEq n_d] [DecidableEq n_a]
    (D : DescriptorDecomposition n_d n_a) : Matrix (n_d ⊕ n_a) n_a ℝ :=
  D.Mᵀ * fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ)

/-- Definitional unfolding of `DescriptorDecomposition.perpT`. -/
theorem DescriptorDecomposition.perpT_def {n_d n_a : Type*} [Fintype n_d] [Fintype n_a]
    [DecidableEq n_d] [DecidableEq n_a] (D : DescriptorDecomposition n_d n_a) :
    D.perpT = D.Mᵀ * fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) := by rfl

/-- Canonical trivial decomposition for `Z = fromBlocks 1 0 0 0` with `M = 1`, `N = 1`. -/
noncomputable def canonicalDescriptorDecomposition (n_d n_a : Type*) [Fintype n_d] [Fintype n_a]
    [DecidableEq n_d] [DecidableEq n_a] : DescriptorDecomposition n_d n_a where
  Z := fromBlocks (1 : Matrix n_d n_d ℝ) 0 0 (0 : Matrix n_a n_a ℝ)
  M := 1
  N := 1
  hM := isUnit_one
  hN := isUnit_one
  hMZN := by simp

variable {n_d n_a : Type*} [Fintype n_d] [Fintype n_a] [DecidableEq n_d] [DecidableEq n_a]

@[simp]
theorem canonicalDescriptorDecomposition_Z :
    (canonicalDescriptorDecomposition n_d n_a).Z =
      fromBlocks (1 : Matrix n_d n_d ℝ) 0 0 (0 : Matrix n_a n_a ℝ) := by rfl

@[simp]
theorem canonicalDescriptorDecomposition_M :
    (canonicalDescriptorDecomposition n_d n_a).M = 1 := by rfl

@[simp]
theorem canonicalDescriptorDecomposition_N :
    (canonicalDescriptorDecomposition n_d n_a).N = 1 := by rfl

@[simp]
theorem canonicalDescriptorDecomposition_perpT :
    (canonicalDescriptorDecomposition n_d n_a).perpT =
      fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) := by
  simp [DescriptorDecomposition.perpT]

private lemma inv_mul_cancel_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : IsUnit A) : A⁻¹ * A = 1 := by
  let _ : Invertible A := hA.invertible
  exact Matrix.inv_mul_of_invertible A

private lemma mul_inv_cancel_of_isUnit {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : IsUnit A) : A * A⁻¹ = 1 := by
  let _ : Invertible A := hA.invertible
  exact Matrix.mul_inv_of_invertible A

/-- Expresses `Z = M⁻¹ * fromBlocks 1 0 0 0 * N⁻¹` (Eq. `(23a)`, `arxiv_final.tex:439`). -/
theorem DescriptorDecomposition.Z_eq (D : DescriptorDecomposition n_d n_a) :
    D.Z = D.M⁻¹ * fromBlocks (1 : Matrix n_d n_d ℝ) 0 0 (0 : Matrix n_a n_a ℝ) * D.N⁻¹ := by
  calc D.Z = (D.M⁻¹ * D.M) * D.Z * (D.N * D.N⁻¹) := by
        rw [inv_mul_cancel_of_isUnit D.hM, mul_inv_cancel_of_isUnit D.hN, one_mul, mul_one]
    _ = D.M⁻¹ * (D.M * D.Z * D.N) * D.N⁻¹ := by simp only [Matrix.mul_assoc]
    _ = D.M⁻¹ * fromBlocks 1 0 0 0 * D.N⁻¹ := by rw [D.hMZN]

/-- Orthogonality `Zᵀ * Z_perpT = 0` for the descriptor decomposition. -/
@[simp]
theorem DescriptorDecomposition.Z_transpose_mul_perpT (D : DescriptorDecomposition n_d n_a) :
    D.Zᵀ * D.perpT = 0 := by
  rw [D.Z_eq, D.perpT_def]
  have hprod : D.M⁻¹ᵀ * D.Mᵀ = (1 : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) := by
    rw [← Matrix.transpose_mul, mul_inv_cancel_of_isUnit D.hM, transpose_one]
  let Z0 : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ :=
    fromBlocks (1 : Matrix n_d n_d ℝ) 0 0 (0 : Matrix n_a n_a ℝ)
  let R0 : Matrix (n_d ⊕ n_a) n_a ℝ :=
    fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ)
  have hkill : Z0ᵀ * R0 = 0 := by
    change (fromBlocks (1 : Matrix n_d n_d ℝ) 0 0 (0 : Matrix n_a n_a ℝ))ᵀ *
        fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) = 0
    rw [fromBlocks_transpose, transpose_one, transpose_zero]
    ext (i | i) j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type]
  calc
    (D.M⁻¹ * Z0 * D.N⁻¹)ᵀ * (D.Mᵀ * R0)
      = D.N⁻¹ᵀ * Z0ᵀ * (D.M⁻¹ᵀ * D.Mᵀ) * R0 := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
    _ = D.N⁻¹ᵀ * (Z0ᵀ * R0) := by
          rw [hprod, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hkill, Matrix.mul_zero]

/-- Orthogonality `Z_perpTᵀ * Z = 0` for the descriptor decomposition. -/
@[simp]
theorem DescriptorDecomposition.perpT_transpose_mul_Z (D : DescriptorDecomposition n_d n_a) :
    D.perpTᵀ * D.Z = 0 := by
  have ht : (D.Zᵀ * D.perpT)ᵀ = D.perpTᵀ * D.Z := by
    rw [Matrix.transpose_mul, transpose_transpose]
  rw [← ht, D.Z_transpose_mul_perpT, transpose_zero]

/-- For `P = X * Z + Z_perpT * Y`, `Zᵀ * P = Zᵀ * X * Z`. -/
theorem DescriptorDecomposition.Z_transpose_mul_P_eq (D : DescriptorDecomposition n_d n_a)
    (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ) (Y : Matrix n_a (n_d ⊕ n_a) ℝ) :
    D.Zᵀ * (X * D.Z + D.perpT * Y) = D.Zᵀ * X * D.Z := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.Z_transpose_mul_perpT,
    Matrix.zero_mul, add_zero]

/-- Symmetry `Zᵀ * P = Pᵀ * Z` and positive semidefiniteness `(Zᵀ * P).PosSemidef` for
`P = X * Z + Z_perpT * Y` whenever `X.PosSemidef`. -/
theorem DescriptorDecomposition.descriptor_lyapunov_symm_posSemidef
    (D : DescriptorDecomposition n_d n_a) {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ}
    (hX : X.PosSemidef) (Y : Matrix n_a (n_d ⊕ n_a) ℝ) :
    let P := X * D.Z + D.perpT * Y
    D.Zᵀ * P = Pᵀ * D.Z ∧ (D.Zᵀ * P).PosSemidef := by
  intro P
  have hZP : D.Zᵀ * P = D.Zᵀ * X * D.Z := D.Z_transpose_mul_P_eq X Y
  have hXsym : Xᵀ = X := by simpa [conjTranspose_eq_transpose_of_trivial] using hX.isHermitian.eq
  have hsymm : (D.Zᵀ * X * D.Z).IsSymm := by
    rw [IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hXsym,
      Matrix.mul_assoc]
  have hPZ : Pᵀ * D.Z = D.Zᵀ * P := by
    rw [← Matrix.transpose_transpose D.Z, ← Matrix.transpose_mul, transpose_transpose, hZP,
      hsymm.eq]
  refine ⟨hPZ.symm, ?_⟩
  rw [hZP]
  simpa [conjTranspose_eq_transpose_of_trivial] using hX.conjTranspose_mul_mul_same D.Z

omit [DecidableEq n_d] [DecidableEq n_a] in
private lemma euclideanNorm_sumElim_zero (u : n_d → ℝ) :
    euclideanNorm (Sum.elim u (0 : n_a → ℝ)) = euclideanNorm u := by
  have hsq : euclideanNorm (Sum.elim u (0 : n_a → ℝ)) ^ 2 = euclideanNorm u ^ 2 := by
    rw [euclideanNorm_sumElim_sq, euclideanNorm_zero]
    ring
  nlinarith [euclideanNorm_nonneg (Sum.elim u (0 : n_a → ℝ)), euclideanNorm_nonneg u]

/-- Differential-coordinate equivalence:
`D.Z *ᵥ e = D.M⁻¹ *ᵥ Sum.elim ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) 0`. -/
theorem DescriptorDecomposition.Z_mulVec_eq (D : DescriptorDecomposition n_d n_a)
    (e : n_d ⊕ n_a → ℝ) :
    D.Z *ᵥ e = D.M⁻¹ *ᵥ Sum.elim ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) (0 : n_a → ℝ) := by
  conv_lhs => rw [D.Z_eq]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  congr 1
  rw [fromBlocks_mulVec, one_mulVec, zero_mulVec]
  ext (i | j) <;> simp

/-- Upper and lower quadratic bounds on `e ⬝ᵥ (Zᵀ * P) *ᵥ e` in terms of the normalized
differential coordinates `(D.N⁻¹ *ᵥ e) ∘ Sum.inl` when `X.PosDef`. -/
theorem DescriptorDecomposition.dotProduct_Z_transpose_mul_P_pos_bound
    (D : DescriptorDecomposition n_d n_a) {X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ}
    (hX : X.PosDef) (Y : Matrix n_a (n_d ⊕ n_a) ℝ) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ 0 < c_max ∧ ∀ e : n_d ⊕ n_a → ℝ,
      c_min * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2 ≤
        e ⬝ᵥ (D.Zᵀ * (X * D.Z + D.perpT * Y)) *ᵥ e ∧
      e ⬝ᵥ (D.Zᵀ * (X * D.Z + D.perpT * Y)) *ᵥ e ≤
        c_max * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2 := by
  obtain ⟨a, b, ha, hb, hXquad⟩ := posDef_exists_quadratic_bounds hX
  refine ⟨a / (‖D.M‖ + 1) ^ 2, b * (‖D.M⁻¹‖ + 1) ^ 2, by positivity, by positivity, fun e ↦ ?_⟩
  rw [D.Z_transpose_mul_P_eq]
  have hquad : (D.Z *ᵥ e) ⬝ᵥ X *ᵥ (D.Z *ᵥ e) = e ⬝ᵥ (D.Zᵀ * X * D.Z) *ᵥ e := by
    rw [Matrix.mul_assoc, dotProduct_transpose_mul_mulVec, mulVec_mulVec]
  rw [← hquad]
  have hZe := D.Z_mulVec_eq e
  have hZe_upper : euclideanNorm (D.Z *ᵥ e) ≤
      (‖D.M⁻¹‖ + 1) * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) := by
    rw [hZe]
    have h1 := mulVec_euclideanNorm_le D.M⁻¹ (Sum.elim ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) 0)
    rw [euclideanNorm_sumElim_zero] at h1
    nlinarith [euclideanNorm_nonneg ((D.N⁻¹ *ᵥ e) ∘ Sum.inl)]
  have hZe_lower : euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ≤
      (‖D.M‖ + 1) * euclideanNorm (D.Z *ᵥ e) := by
    have hMz : D.M *ᵥ (D.Z *ᵥ e) = Sum.elim ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) (0 : n_a → ℝ) := by
      rw [hZe, mulVec_mulVec, mul_inv_cancel_of_isUnit D.hM, one_mulVec]
    have h1 := mulVec_euclideanNorm_le D.M (D.Z *ᵥ e)
    rw [hMz, euclideanNorm_sumElim_zero] at h1
    nlinarith [euclideanNorm_nonneg (D.Z *ᵥ e)]
  obtain ⟨hlo, hhi⟩ := hXquad (D.Z *ᵥ e)
  constructor
  · have hsq : euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2 ≤
        euclideanNorm (D.Z *ᵥ e) ^ 2 * (‖D.M‖ + 1) ^ 2 := by
      calc euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2
          ≤ ((‖D.M‖ + 1) * euclideanNorm (D.Z *ᵥ e)) ^ 2 :=
            pow_le_pow_left₀ (euclideanNorm_nonneg _) hZe_lower 2
        _ = euclideanNorm (D.Z *ᵥ e) ^ 2 * (‖D.M‖ + 1) ^ 2 := by ring
    have hdiv : euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2 / (‖D.M‖ + 1) ^ 2 ≤
        euclideanNorm (D.Z *ᵥ e) ^ 2 := (div_le_iff₀ (by positivity)).mpr hsq
    calc (a / (‖D.M‖ + 1) ^ 2) * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2
        = a * (euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2 / (‖D.M‖ + 1) ^ 2) := by ring
      _ ≤ a * euclideanNorm (D.Z *ᵥ e) ^ 2 := mul_le_mul_of_nonneg_left hdiv ha.le
      _ ≤ (D.Z *ᵥ e) ⬝ᵥ X *ᵥ (D.Z *ᵥ e) := hlo
  · have hsq : euclideanNorm (D.Z *ᵥ e) ^ 2 ≤
        (‖D.M⁻¹‖ + 1) ^ 2 * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2 := by
      calc euclideanNorm (D.Z *ᵥ e) ^ 2
          ≤ ((‖D.M⁻¹‖ + 1) * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl)) ^ 2 :=
            pow_le_pow_left₀ (euclideanNorm_nonneg _) hZe_upper 2
        _ = (‖D.M⁻¹‖ + 1) ^ 2 * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2 := by ring
    calc (D.Z *ᵥ e) ⬝ᵥ X *ᵥ (D.Z *ᵥ e)
        ≤ b * euclideanNorm (D.Z *ᵥ e) ^ 2 := hhi
      _ ≤ b * ((‖D.M⁻¹‖ + 1) ^ 2 * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hb.le
      _ = b * (‖D.M⁻¹‖ + 1) ^ 2 * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) ^ 2 := by ring

/-- When `v` lies in the range of `D.Z` (`(D.M *ᵥ v) ∘ Sum.inr = 0`, as for `v = D.Z *ᵥ e'`),
the pairing `v ⬝ᵥ P *ᵥ e` with `P = X * D.Z + D.perpT * Y` kills the `D.perpT * Y` term and
factors solely through the differential coordinates `(D.N⁻¹ *ᵥ e) ∘ Sum.inl`. -/
theorem DescriptorDecomposition.abs_dotProduct_P_mulVec_le
    (D : DescriptorDecomposition n_d n_a) (X : Matrix (n_d ⊕ n_a) (n_d ⊕ n_a) ℝ)
    (Y : Matrix n_a (n_d ⊕ n_a) ℝ) {v : n_d ⊕ n_a → ℝ}
    (hv : (D.M *ᵥ v) ∘ Sum.inr = 0) (e : n_d ⊕ n_a → ℝ) :
    |v ⬝ᵥ (X * D.Z + D.perpT * Y) *ᵥ e| ≤
      ‖X‖ * ‖D.M⁻¹‖ * euclideanNorm v * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) := by
  have hperp_zero : v ⬝ᵥ (D.perpT * Y) *ᵥ e = 0 := by
    rw [D.perpT_def, Matrix.mul_assoc, ← mulVec_mulVec]
    have hkill : (fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ))ᵀ *ᵥ (D.M *ᵥ v) = 0 := by
      ext j
      rw [transpose_fromRows, transpose_zero, transpose_one]
      have hrow :
          (fromCols (0 : Matrix n_a n_d ℝ) (1 : Matrix n_a n_a ℝ) *ᵥ (D.M *ᵥ v)) j =
            ((D.M *ᵥ v) ∘ Sum.inr) j := by
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      rw [hrow, hv]
    have hassoc :
        v ⬝ᵥ D.Mᵀ *ᵥ ((fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) * Y) *ᵥ e) =
          ((fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ))ᵀ *ᵥ (D.M *ᵥ v)) ⬝ᵥ
            (Y *ᵥ e) := by
      calc
        v ⬝ᵥ D.Mᵀ *ᵥ ((fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) * Y) *ᵥ e)
          = (D.M *ᵥ v) ⬝ᵥ (fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ) *ᵥ (Y *ᵥ e)) := by
              rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        _ = ((fromRows (0 : Matrix n_d n_a ℝ) (1 : Matrix n_a n_a ℝ))ᵀ *ᵥ (D.M *ᵥ v)) ⬝ᵥ
              (Y *ᵥ e) := by
              rw [dotProduct_mulVec, ← mulVec_transpose]
    rw [hassoc, hkill, zero_dotProduct]
  have hsplit : v ⬝ᵥ (X * D.Z + D.perpT * Y) *ᵥ e = v ⬝ᵥ X *ᵥ (D.Z *ᵥ e) := by
    rw [Matrix.add_mulVec, dotProduct_add, hperp_zero, add_zero, ← mulVec_mulVec]
  rw [hsplit]
  have hcs := abs_dotProduct_le_euclideanNorm v (X *ᵥ (D.Z *ᵥ e))
  have hXbound := mulVec_euclideanNorm_le X (D.Z *ᵥ e)
  have hZbound : euclideanNorm (D.Z *ᵥ e) ≤
      ‖D.M⁻¹‖ * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) := by
    rw [D.Z_mulVec_eq e]
    have h1 := mulVec_euclideanNorm_le D.M⁻¹ (Sum.elim ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) (0 : n_a → ℝ))
    rwa [euclideanNorm_sumElim_zero] at h1
  calc |v ⬝ᵥ X *ᵥ (D.Z *ᵥ e)|
      ≤ euclideanNorm v * euclideanNorm (X *ᵥ (D.Z *ᵥ e)) := hcs
    _ ≤ euclideanNorm v * (‖X‖ * euclideanNorm (D.Z *ᵥ e)) :=
        mul_le_mul_of_nonneg_left hXbound (euclideanNorm_nonneg v)
    _ ≤ euclideanNorm v * (‖X‖ * (‖D.M⁻¹‖ * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hZbound (norm_nonneg X)) (euclideanNorm_nonneg v)
    _ = ‖X‖ * ‖D.M⁻¹‖ * euclideanNorm v * euclideanNorm ((D.N⁻¹ *ᵥ e) ∘ Sum.inl) := by ring

/-- When `v` lies in the range of `D.Z`, we have `(D.M *ᵥ (D.Z *ᵥ z)) ∘ Sum.inr = 0`. -/
theorem DescriptorDecomposition.M_mulVec_Z_mulVec_inr (D : DescriptorDecomposition n_d n_a)
    (z : n_d ⊕ n_a → ℝ) :
    (D.M *ᵥ (D.Z *ᵥ z)) ∘ Sum.inr = 0 := by
  rw [D.Z_mulVec_eq, mulVec_mulVec, mul_inv_cancel_of_isUnit D.hM, one_mulVec]
  ext j
  rfl

end DescriptorCongruence

section ObserverLMI

variable {n n_f p q n_g n_m : Type*} [Fintype n] [Fintype p] [Fintype n_g] [Fintype n_m]

/-- Top-left `(n × n)` block `Ω` of the observer LMI:
`Aᵀ * P + Pᵀ * A - Cᵀ * R - Rᵀ * C + ε • (Gᵀ * G) + Γᵀ * Γ`. -/
def observerLMIOmega (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε : ℝ) : Matrix n n ℝ :=
  Aᵀ * P + Pᵀ * A - Cᵀ * R - Rᵀ * C + ε • (Gᵀ * G) + Γᵀ * Γ

/-- Definitional unfolding of `observerLMIOmega`. -/
theorem observerLMIOmega_def (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε : ℝ) :
    observerLMIOmega A C G Γ P R ε =
      Aᵀ * P + Pᵀ * A - Cᵀ * R - Rᵀ * C + ε • (Gᵀ * G) + Γᵀ * Γ := by rfl

/-- `observerLMIOmega` is always symmetric. -/
theorem observerLMIOmega_isSymm (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε : ℝ) :
    (observerLMIOmega A C G Γ P R ε).IsSymm := by
  rw [observerLMIOmega_def, IsSymm]
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul,
    transpose_transpose, Matrix.transpose_smul]
  abel

/-- Top-left `(n ⊕ n_f) × (n ⊕ n_f)` block of the observer LMI corresponding to the
disturbance-free Lyapunov–Lipschitz subsystem. -/
def observerLMITopBlock [DecidableEq n_f] (A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (C : Matrix p n ℝ) (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε : ℝ) : Matrix (n ⊕ n_f) (n ⊕ n_f) ℝ :=
  fromBlocks (observerLMIOmega A C G Γ P R ε) (Pᵀ * F) (Fᵀ * P) (-(ε • (1 : Matrix n_f n_f ℝ)))

/-- Definitional unfolding of `observerLMITopBlock`. -/
theorem observerLMITopBlock_def [DecidableEq n_f] (A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (C : Matrix p n ℝ) (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε : ℝ) :
    observerLMITopBlock A F C G Γ P R ε =
      fromBlocks (observerLMIOmega A C G Γ P R ε) (Pᵀ * F) (Fᵀ * P)
        (-(ε • (1 : Matrix n_f n_f ℝ))) := by rfl

/-- Full `3 × 3` block observer LMI indexed by `(n ⊕ n_f) ⊕ q`:
`[[Ω, Pᵀ F, Pᵀ B_w - Rᵀ D_w], [Fᵀ P, -ε I, 0], [B_wᵀ P - D_wᵀ R, 0, -γ I]]`. -/
def observerLMI [DecidableEq n_f] [DecidableEq q] (A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (C : Matrix p n ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε γ : ℝ) :
    Matrix ((n ⊕ n_f) ⊕ q) ((n ⊕ n_f) ⊕ q) ℝ :=
  fromBlocks
    (observerLMITopBlock A F C G Γ P R ε)
    (fromRows (Pᵀ * B_w - Rᵀ * D_w) (0 : Matrix n_f q ℝ))
    (fromCols (B_wᵀ * P - D_wᵀ * R) (0 : Matrix q n_f ℝ))
    (-(γ • (1 : Matrix q q ℝ)))

/-- Definitional unfolding of `observerLMI`. -/
theorem observerLMI_def [DecidableEq n_f] [DecidableEq q] (A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (C : Matrix p n ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε γ : ℝ) :
    observerLMI A F C B_w D_w G Γ P R ε γ =
      fromBlocks
        (observerLMITopBlock A F C G Γ P R ε)
        (fromRows (Pᵀ * B_w - Rᵀ * D_w) (0 : Matrix n_f q ℝ))
        (fromCols (B_wᵀ * P - D_wᵀ * R) (0 : Matrix q n_f ℝ))
        (-(γ • (1 : Matrix q q ℝ))) := by rfl

/-- The nonlinear observer matrix inequality written directly in terms of `(P, L)`:
`[[(A - L * C)ᵀ * P + Pᵀ * (A - L * C) + ε Gᵀ G + Γᵀ Γ, Pᵀ F, Pᵀ (B_w - L D_w)], ...]`. -/
def observerNLMI [DecidableEq n_f] [DecidableEq q] (A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (C : Matrix p n ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (L : Matrix n p ℝ) (ε γ : ℝ) :
    Matrix ((n ⊕ n_f) ⊕ q) ((n ⊕ n_f) ⊕ q) ℝ :=
  observerLMI A F C B_w D_w G Γ P (Lᵀ * P) ε γ

/-- Explicit expansion of `observerNLMI`'s `(1,1)` block as
`(A - L * C)ᵀ * P + Pᵀ * (A - L * C) + ε • (Gᵀ * G) + Γᵀ * Γ`. -/
theorem observerNLMI_omega_eq (A : Matrix n n ℝ) (C : Matrix p n ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (L : Matrix n p ℝ) (ε : ℝ) :
    observerLMIOmega A C G Γ P (Lᵀ * P) ε =
      (A - L * C)ᵀ * P + Pᵀ * (A - L * C) + ε • (Gᵀ * G) + Γᵀ * Γ := by
  rw [observerLMIOmega_def]
  rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]
  abel

/-- Explicit expansion of `observerNLMI`'s `(3,1)` block as `(B_w - L * D_w)ᵀ * P`. -/
theorem observerNLMI_dist_eq (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (P : Matrix n n ℝ) (L : Matrix n p ℝ) :
    B_wᵀ * P - D_wᵀ * (Lᵀ * P) = (B_w - L * D_w)ᵀ * P := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.sub_mul, Matrix.mul_assoc]

/-- Algebraic congruence equivalence: when `P` is invertible (`IsUnit P`) and `L = (Pᵀ)⁻¹ * Rᵀ`,
we have `Lᵀ * P = R` and `observerNLMI ... P L ε γ = observerLMI ... P R ε γ`. -/
theorem observerLMI_eq_observerNLMI [DecidableEq n] [DecidableEq n_f] [DecidableEq q]
    (A : Matrix n n ℝ) (F : Matrix n n_f ℝ) (C : Matrix p n ℝ)
    (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    {P : Matrix n n ℝ} (hP : IsUnit P) (R : Matrix p n ℝ) (ε γ : ℝ) :
    observerLMI A F C B_w D_w G Γ P R ε γ =
      observerNLMI A F C B_w D_w G Γ P ((Pᵀ)⁻¹ * Rᵀ) ε γ := by
  rw [observerNLMI]
  have hLP : (((Pᵀ)⁻¹ * Rᵀ)ᵀ * P) = R := by
    rw [Matrix.transpose_mul, transpose_transpose, Matrix.transpose_nonsing_inv,
      transpose_transpose, Matrix.mul_assoc, inv_mul_cancel_of_isUnit hP, Matrix.mul_one]
  rw [hLP]

/-- Symmetry of `observerLMI`. -/
theorem observerLMI_isSymm [DecidableEq n_f] [DecidableEq q] (A : Matrix n n ℝ) (F : Matrix n n_f ℝ)
    (C : Matrix p n ℝ) (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (R : Matrix p n ℝ) (ε γ : ℝ) :
    (observerLMI A F C B_w D_w G Γ P R ε γ).IsSymm := by
  rw [observerLMI_def, IsSymm, fromBlocks_transpose]
  rw [observerLMITopBlock_def, fromBlocks_transpose, (observerLMIOmega_isSymm A C G Γ P R ε).eq,
    Matrix.transpose_mul, transpose_transpose, Matrix.transpose_mul, transpose_transpose,
    Matrix.transpose_neg, Matrix.transpose_smul, transpose_one,
    transpose_fromCols, transpose_zero, transpose_fromRows, transpose_zero,
    Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, transpose_transpose,
    Matrix.transpose_neg, Matrix.transpose_smul, transpose_one]
  rfl

private lemma sumElim_dotProduct_fromBlocks_mulVec {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ m₁ ℝ) (B : Matrix m₁ m₂ ℝ) (C : Matrix m₂ m₁ ℝ) (D : Matrix m₂ m₂ ℝ)
    (u : m₁ → ℝ) (v : m₂ → ℝ) :
    Sum.elim u v ⬝ᵥ fromBlocks A B C D *ᵥ Sum.elim u v =
      u ⬝ᵥ A *ᵥ u + u ⬝ᵥ B *ᵥ v + v ⬝ᵥ C *ᵥ u + v ⬝ᵥ D *ᵥ v := by
  rw [fromBlocks_mulVec, dotProduct_block]
  have h1 : (Sum.elim u v : m₁ ⊕ m₂ → ℝ) ∘ Sum.inl = u := by ext i; rfl
  have h2 : (Sum.elim u v : m₁ ⊕ m₂ → ℝ) ∘ Sum.inr = v := by ext i; rfl
  simp only [h1, h2]
  have h3 : (Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v)) ∘ Sum.inl = A *ᵥ u + B *ᵥ v := by
    ext i; rfl
  have h4 : (Sum.elim (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v)) ∘ Sum.inr = C *ᵥ u + D *ᵥ v := by
    ext i; rfl
  rw [h3, h4, dotProduct_add, dotProduct_add]
  ring

/-- Exact quadratic expansion of `observerNLMI` on `Ψ = Sum.elim (Sum.elim e Δf) w`:
`Ψ ⬝ᵥ observerNLMI *ᵥ Ψ = 2 * (((A - L*C)*ᵥe + F*ᵥΔf + (B_w - L*D_w)*ᵥw) ⬝ᵥ P*ᵥe) +
 ‖Γ *ᵥ e‖² - γ * ‖w‖² + ε * (‖G *ᵥ e‖² - ‖Δf‖²)`. -/
theorem observerNLMI_quadratic_identity [Fintype n_f] [Fintype q] [DecidableEq n_f] [DecidableEq q]
    (A : Matrix n n ℝ) (F : Matrix n n_f ℝ) (C : Matrix p n ℝ)
    (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    (P : Matrix n n ℝ) (L : Matrix n p ℝ) (ε γ : ℝ)
    (e : n → ℝ) (Δf : n_f → ℝ) (w : q → ℝ) :
    let Ψ := Sum.elim (Sum.elim e Δf) w
    Ψ ⬝ᵥ observerNLMI A F C B_w D_w G Γ P L ε γ *ᵥ Ψ =
      2 * (((A - L * C) *ᵥ e + F *ᵥ Δf + (B_w - L * D_w) *ᵥ w) ⬝ᵥ P *ᵥ e) +
        euclideanNorm (Γ *ᵥ e) ^ 2 - γ * euclideanNorm w ^ 2 +
        ε * (euclideanNorm (G *ᵥ e) ^ 2 - euclideanNorm Δf ^ 2) := by
  intro Ψ
  rw [observerNLMI, observerLMI_def]
  dsimp only [Ψ]
  rw [sumElim_dotProduct_fromBlocks_mulVec, observerLMITopBlock_def,
    sumElim_dotProduct_fromBlocks_mulVec, observerNLMI_omega_eq]
  have h12 :
      Sum.elim e Δf ⬝ᵥ fromRows (Pᵀ * B_w - (Lᵀ * P)ᵀ * D_w) (0 : Matrix n_f q ℝ) *ᵥ w =
        ((B_w - L * D_w) *ᵥ w) ⬝ᵥ P *ᵥ e := by
    rw [fromRows_mulVec, zero_mulVec, dotProduct_block]
    have hl : (Sum.elim e Δf : n ⊕ n_f → ℝ) ∘ Sum.inl = e := by ext i; rfl
    have hr : (Sum.elim e Δf : n ⊕ n_f → ℝ) ∘ Sum.inr = Δf := by ext i; rfl
    have hrl : (Sum.elim ((Pᵀ * B_w - (Lᵀ * P)ᵀ * D_w) *ᵥ w) (0 : n_f → ℝ)) ∘ Sum.inl =
        (Pᵀ * B_w - (Lᵀ * P)ᵀ * D_w) *ᵥ w := by ext i; rfl
    have hrr : (Sum.elim ((Pᵀ * B_w - (Lᵀ * P)ᵀ * D_w) *ᵥ w) (0 : n_f → ℝ)) ∘ Sum.inr = 0 := by
      ext i; rfl
    rw [hl, hr, hrl, hrr, dotProduct_zero, add_zero]
    have hrew : Pᵀ * B_w - (Lᵀ * P)ᵀ * D_w = Pᵀ * (B_w - L * D_w) := by
      rw [Matrix.mul_sub, Matrix.transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [hrew, dotProduct_transpose_mul_mulVec, dotProduct_comm]
  have h21 :
      w ⬝ᵥ fromCols (B_wᵀ * P - D_wᵀ * (Lᵀ * P)) (0 : Matrix q n_f ℝ) *ᵥ Sum.elim e Δf =
        ((B_w - L * D_w) *ᵥ w) ⬝ᵥ P *ᵥ e := by
    have hfc :
        fromCols (B_wᵀ * P - D_wᵀ * (Lᵀ * P)) (0 : Matrix q n_f ℝ) *ᵥ Sum.elim e Δf =
          (B_wᵀ * P - D_wᵀ * (Lᵀ * P)) *ᵥ e := by
      ext i
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    rw [hfc, observerNLMI_dist_eq, dotProduct_transpose_mul_mulVec]
  rw [h12, h21]
  simp only [add_mulVec, smul_mulVec, neg_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_neg, smul_eq_mul]
  have hA1 : e ⬝ᵥ ((A - L * C)ᵀ * P) *ᵥ e = ((A - L * C) *ᵥ e) ⬝ᵥ P *ᵥ e :=
    dotProduct_transpose_mul_mulVec (A - L * C) P e e
  have hA2 : e ⬝ᵥ (Pᵀ * (A - L * C)) *ᵥ e = ((A - L * C) *ᵥ e) ⬝ᵥ P *ᵥ e := by
    rw [dotProduct_transpose_mul_mulVec P (A - L * C) e e, dotProduct_comm]
  have hF1 : e ⬝ᵥ (Pᵀ * F) *ᵥ Δf = (F *ᵥ Δf) ⬝ᵥ P *ᵥ e := by
    rw [dotProduct_transpose_mul_mulVec P F e Δf, dotProduct_comm]
  have hF2 : Δf ⬝ᵥ (Fᵀ * P) *ᵥ e = (F *ᵥ Δf) ⬝ᵥ P *ᵥ e :=
    dotProduct_transpose_mul_mulVec F P Δf e
  have hG : e ⬝ᵥ (Gᵀ * G) *ᵥ e = euclideanNorm (G *ᵥ e) ^ 2 := by
    rw [dotProduct_transpose_mul_mulVec G G e e, euclideanNorm_sq_eq_dotProduct]
  have hΓ : e ⬝ᵥ (Γᵀ * Γ) *ᵥ e = euclideanNorm (Γ *ᵥ e) ^ 2 := by
    rw [dotProduct_transpose_mul_mulVec Γ Γ e e, euclideanNorm_sq_eq_dotProduct]
  have hΔ : Δf ⬝ᵥ Δf = euclideanNorm Δf ^ 2 := (euclideanNorm_sq_eq_dotProduct Δf).symm
  have hw : w ⬝ᵥ w = euclideanNorm w ^ 2 := (euclideanNorm_sq_eq_dotProduct w).symm
  rw [hA1, hA2, hF1, hF2, hG, hΓ, hΔ, hw, add_dotProduct, add_dotProduct]
  ring

/-- Quadratic $\mathcal{S}$-procedure dissipation inequality: if `(-observerLMI).PosDef`,
`P` is invertible with `L = (Pᵀ)⁻¹ * Rᵀ`, `0 ≤ ε`, and `euclideanNorm Δf ≤ euclideanNorm (G *ᵥ e)`,
then there exists `δ > 0` (uniform in `e, Δf, w`) such that
`2 * (((A - L*C)*ᵥe + F*ᵥΔf + (B_w - L*D_w)*ᵥw) ⬝ᵥ P*ᵥe) + ‖Γ*ᵥe‖² - γ * ‖w‖² ≤
 -δ * (‖e‖² + ‖Δf‖² + ‖w‖²)`. -/
theorem sProcedure_lmi_dissipation [Fintype n_f] [Fintype q] [DecidableEq n] [DecidableEq n_f]
    [DecidableEq q] (A : Matrix n n ℝ) (F : Matrix n n_f ℝ) (C : Matrix p n ℝ)
    (B_w : Matrix n q ℝ) (D_w : Matrix p q ℝ)
    (G : Matrix n_g n ℝ) (Γ : Matrix n_m n ℝ)
    {P : Matrix n n ℝ} (hP : IsUnit P) (R : Matrix p n ℝ) {ε γ : ℝ} (hε : 0 ≤ ε)
    (hLMI : (-observerLMI A F C B_w D_w G Γ P R ε γ).PosDef) :
    let L := (Pᵀ)⁻¹ * Rᵀ
    ∃ δ : ℝ, 0 < δ ∧ ∀ (e : n → ℝ) (Δf : n_f → ℝ) (w : q → ℝ),
      euclideanNorm Δf ≤ euclideanNorm (G *ᵥ e) →
      2 * (((A - L * C) *ᵥ e + F *ᵥ Δf + (B_w - L * D_w) *ᵥ w) ⬝ᵥ P *ᵥ e) +
        euclideanNorm (Γ *ᵥ e) ^ 2 - γ * euclideanNorm w ^ 2 ≤
        -δ * (euclideanNorm e ^ 2 + euclideanNorm Δf ^ 2 + euclideanNorm w ^ 2) := by
  intro L
  obtain ⟨δ, hδ, hcoerc⟩ := neg_posDef_exists_coercive hLMI
  refine ⟨δ, hδ, fun e Δf w hLip ↦ ?_⟩
  let Ψ := Sum.elim (Sum.elim e Δf) w
  have h1 := hcoerc Ψ
  rw [observerLMI_eq_observerNLMI A F C B_w D_w G Γ hP R ε γ] at h1
  change Ψ ⬝ᵥ observerNLMI A F C B_w D_w G Γ P L ε γ *ᵥ Ψ ≤ -δ * euclideanNorm Ψ ^ 2 at h1
  have hid := observerNLMI_quadratic_identity A F C B_w D_w G Γ P L ε γ e Δf w
  change Ψ ⬝ᵥ observerNLMI A F C B_w D_w G Γ P L ε γ *ᵥ Ψ = _ at hid
  have hΨnorm : euclideanNorm Ψ ^ 2 =
      euclideanNorm e ^ 2 + euclideanNorm Δf ^ 2 + euclideanNorm w ^ 2 := by
    rw [euclideanNorm_sumElim_sq, euclideanNorm_sumElim_sq]
  have hLipSq : 0 ≤ ε * (euclideanNorm (G *ᵥ e) ^ 2 - euclideanNorm Δf ^ 2) := by
    have hsq : euclideanNorm Δf ^ 2 ≤ euclideanNorm (G *ᵥ e) ^ 2 :=
      pow_le_pow_left₀ (euclideanNorm_nonneg Δf) hLip 2
    exact mul_nonneg hε (sub_nonneg.mpr hsq)
  rw [hid, hΨnorm] at h1
  linarith

end ObserverLMI

end Papers.arxiv_2206_07623
