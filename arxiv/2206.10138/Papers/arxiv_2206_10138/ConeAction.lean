module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Analysis.Matrix.GeometricMean
public import TauCeti.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Congruence Action, Orthogonal Invariance, and Cone Product on `𝒫_m`

This module formalizes the foundational definitions and properties in Section 2 of Bagyan and
Richards (`arXiv:2206.10138`): the transitive congruence action `g · A = g A gᵀ` of `GL(m, ℝ)` on
the cone `TauCeti.PosDefMatrix m` of `m × m` real positive definite symmetric matrices, the
stabilizer `O(m)` of `I_m`, orthogonal invariance of random matrices and functions, the scalar
expectation identity `𝔼(X) = c I_m`, polar decomposition on `GL(m, ℝ)`, and the cone product
`A ∘ B = A^{1/2} B A^{1/2}`.

## Main declarations

* `Papers.arxiv_2206_10138.posDefOne`: the identity matrix `I_m` in `TauCeti.PosDefMatrix m`.
* `Papers.arxiv_2206_10138.glAction`: congruence action `g · A = g A gᵀ` of `GL(m, ℝ)` on
  `TauCeti.PosDefMatrix m`, with group-action laws (`glAction_one`, `glAction_mul`), transitivity
  (`exists_glAction_eq`), and `O(m)` stabilizer (`mem_orthogonalGroup_iff_glAction_posDefOne`).
* `Papers.arxiv_2206_10138.IsOrthogonallyInvariant`: orthogonal invariance `X ≟ k X kᵀ` in
  distribution for all `k ∈ O(m)`.
* `Papers.arxiv_2206_10138.integral_eq_smul_one_of_isOrthogonallyInvariant`: expectation of an
  integrable orthogonally invariant random matrix is a scalar multiple of `I_m`.
* `Papers.arxiv_2206_10138.posDefSqrt`: unique positive definite square root `A^{1/2}` on
  `TauCeti.PosDefMatrix m`.
* `Papers.arxiv_2206_10138.coneConv`: binary cone product `A ∘ B = A^{1/2} B A^{1/2}` on
  `TauCeti.PosDefMatrix m`.

## Source correspondence

* `main.tex`, Section 2, lines 176–205:
  congruence action of `GL(m, ℝ)`, orthogonal invariance, scalar expectation, polar decomposition,
  and `\eqref{eq:composition}`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder

namespace Papers.arxiv_2206_10138

variable {m : ℕ}

/-! ### Positive definite cone elements and `GL(m, ℝ)` congruence action -/

/-- Construct an element of `TauCeti.PosDefMatrix m` from a positive definite real matrix. -/
def mkPosDef (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) : TauCeti.PosDefMatrix m :=
  ⟨⟨A, by
    change star A = A
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA.1.eq⟩, hA⟩

@[simp]
theorem coe_mkPosDef (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    ((mkPosDef A hA : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ) = A := by
  simp [mkPosDef]

/-- Projection from `TauCeti.PosDefMatrix m` to `Matrix (Fin m) (Fin m) ℝ`. -/
@[expose]
def posDefVal (A : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ :=
  (A : Matrix (Fin m) (Fin m) ℝ)

@[simp]
theorem posDefVal_mkPosDef (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.PosDef) :
    posDefVal (mkPosDef A hA) = A := by
  simp [posDefVal]

/-- `posDefVal` is continuous. -/
theorem continuous_posDefVal :
    Continuous (posDefVal : TauCeti.PosDefMatrix m → Matrix (Fin m) (Fin m) ℝ) :=
  continuous_subtype_val.comp continuous_subtype_val

/-- `posDefVal` is a measurable embedding. -/
theorem measurableEmbedding_posDefVal :
    MeasurableEmbedding (posDefVal : TauCeti.PosDefMatrix m → Matrix (Fin m) (Fin m) ℝ) := by
  have h1 : MeasurableEmbedding
      (Subtype.val : TauCeti.PosDefMatrix m →
        selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ)) :=
    MeasurableEmbedding.subtype_coe (TauCeti.measurableSet_posDefMatrix m)
  have h2 : MeasurableEmbedding
      (Subtype.val : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) ℝ) →
        Matrix (Fin m) (Fin m) ℝ) := by
    refine MeasurableEmbedding.subtype_coe ?_
    convert (isClosed_eq (@continuous_id' (Matrix (Fin m) (Fin m) ℝ) _).matrix_transpose
      (@continuous_id' (Matrix (Fin m) (Fin m) ℝ) _)).measurableSet using 1
    ext A
    change star A = A ↔ Aᵀ = A
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h2.comp h1

/-- `posDefVal` is measurable. -/
theorem measurable_posDefVal :
    Measurable (posDefVal : TauCeti.PosDefMatrix m → Matrix (Fin m) (Fin m) ℝ) :=
  measurableEmbedding_posDefVal.measurable

/-- Two measures on `TauCeti.PosDefMatrix m` agree if their pushforwards along `posDefVal` agree. -/
theorem posDefMatrix_measure_ext {μ ν : Measure (TauCeti.PosDefMatrix m)}
    (h : μ.map posDefVal = ν.map posDefVal) : μ = ν :=
  measurableEmbedding_posDefVal.map_injective h

/-- Every element `A : TauCeti.PosDefMatrix m` is positive definite as a matrix. -/
theorem posDef_coe (A : TauCeti.PosDefMatrix m) : (A : Matrix (Fin m) (Fin m) ℝ).PosDef :=
  A.2

/-- Every element `A : TauCeti.PosDefMatrix m` is symmetric (`Aᵀ = A`). -/
theorem transpose_coe (A : TauCeti.PosDefMatrix m) :
    (A : Matrix (Fin m) (Fin m) ℝ)ᵀ = (A : Matrix (Fin m) (Fin m) ℝ) :=
  A.2.1.eq

/-- Extensionality for `TauCeti.PosDefMatrix m` via underlying matrices. -/
theorem posDefMatrix_ext {A B : TauCeti.PosDefMatrix m}
    (h : (A : Matrix (Fin m) (Fin m) ℝ) = (B : Matrix (Fin m) (Fin m) ℝ)) : A = B :=
  Subtype.ext (Subtype.ext h)

/-- The `m × m` identity matrix `I_m` in `TauCeti.PosDefMatrix m`. -/
def posDefOne (m : ℕ) : TauCeti.PosDefMatrix m :=
  mkPosDef 1 Matrix.PosDef.one

@[simp]
theorem coe_posDefOne (m : ℕ) :
    ((posDefOne m : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  simp [posDefOne]

/-- Helper: construct `Matrix.PosDef` from Hermitian symmetry and positivity of `star x ⬝ᵥ (N *ᵥ x)`
on functions `x : Fin m → ℝ`. -/
private theorem posDef_of_re_dotProduct_pos {N : Matrix (Fin m) (Fin m) ℝ}
    (hH : N.IsHermitian) (hpos : ∀ x : Fin m → ℝ, x ≠ 0 → 0 < star x ⬝ᵥ (N *ᵥ x)) :
    N.PosDef := by
  refine ⟨hH, fun x hx ↦ ?_⟩
  have hx' : (x : Fin m → ℝ) ≠ 0 := fun h ↦ hx (Finsupp.ext fun i ↦ congrFun h i)
  have heq : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * N i j * xj) =
      star (x : Fin m → ℝ) ⬝ᵥ (N *ᵥ (x : Fin m → ℝ)) := by
    simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [heq]
  exact hpos (x : Fin m → ℝ) hx'

/-- Congruence `M * A * Mᵀ` of a positive definite matrix by an invertible matrix `M` is
positive definite. -/
theorem posDef_mul_mul_transpose {A M : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hM : IsUnit M) : (M * A * Mᵀ).PosDef := by
  have hdet : IsUnit Mᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine posDef_of_re_dotProduct_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hA.1.eq, ← Matrix.mul_assoc]
  · have hy : Mᵀ *ᵥ x ≠ 0 := by
      intro hzero
      apply hx
      have h1 := congrArg (Mᵀ⁻¹ *ᵥ ·) hzero
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using h1
    have hpos : 0 < star (Mᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ x)) := by
      simpa [RCLike.re_to_real] using hA.re_dotProduct_pos hy
    have hrew : star x ⬝ᵥ ((M * A * Mᵀ) *ᵥ x) = star (Mᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ x)) := by
      calc
        star x ⬝ᵥ ((M * A * Mᵀ) *ᵥ x)
          = x ⬝ᵥ (M *ᵥ (A *ᵥ (Mᵀ *ᵥ x))) := by
              simp only [star_trivial, ← Matrix.mulVec_mulVec]
        _ = (x ᵥ* M) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ x)) := Matrix.dotProduct_mulVec x M (A *ᵥ (Mᵀ *ᵥ x))
        _ = star (Mᵀ *ᵥ x) ⬝ᵥ (A *ᵥ (Mᵀ *ᵥ x)) := by
              rw [star_trivial, Matrix.mulVec_transpose]
    rw [hrew]
    exact hpos

/-- The transitive congruence action `g · A = g A gᵀ` of `GL(m, ℝ)` on `TauCeti.PosDefMatrix m`. -/
def glAction (g : Matrix.GeneralLinearGroup (Fin m) ℝ) (A : TauCeti.PosDefMatrix m) :
    TauCeti.PosDefMatrix m :=
  mkPosDef ((g : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ) *
      (g : Matrix (Fin m) (Fin m) ℝ)ᵀ)
    (posDef_mul_mul_transpose A.2 g.isUnit)

@[simp]
theorem coe_glAction (g : Matrix.GeneralLinearGroup (Fin m) ℝ) (A : TauCeti.PosDefMatrix m) :
    ((glAction g A : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ) =
      (g : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ) *
        (g : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  simp [glAction]

@[simp]
theorem glAction_one (A : TauCeti.PosDefMatrix m) : glAction 1 A = A := by
  apply posDefMatrix_ext
  simp

theorem glAction_mul (g₁ g₂ : Matrix.GeneralLinearGroup (Fin m) ℝ) (A : TauCeti.PosDefMatrix m) :
    glAction (g₁ * g₂) A = glAction g₁ (glAction g₂ A) := by
  apply posDefMatrix_ext
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- The stabilizer of `I_m` under `glAction` is the orthogonal group `O(m)`. -/
theorem mem_orthogonalGroup_iff_glAction_posDefOne (g : Matrix.GeneralLinearGroup (Fin m) ℝ) :
    (g : Matrix (Fin m) (Fin m) ℝ) ∈ Matrix.orthogonalGroup (Fin m) ℝ ↔
      glAction g (posDefOne m) = posDefOne m := by
  rw [Matrix.mem_orthogonalGroup_iff, Subtype.ext_iff, Subtype.ext_iff]
  simp [glAction, posDefOne, mkPosDef]

/-- Embed an orthogonal matrix `k ∈ O(m)` into `GL(m, ℝ)`. -/
def orthToGL (k : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix.GeneralLinearGroup (Fin m) ℝ where
  val := (k : Matrix (Fin m) (Fin m) ℝ)
  inv := (k : Matrix (Fin m) (Fin m) ℝ)ᵀ
  val_inv := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp k.2
  inv_val := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp k.2

@[simp]
theorem coe_orthToGL (k : Matrix.orthogonalGroup (Fin m) ℝ) :
    (orthToGL k : Matrix (Fin m) (Fin m) ℝ) = (k : Matrix (Fin m) (Fin m) ℝ) := by
  simp [orthToGL]

/-- Conjugation `k · A = k A kᵀ` by an orthogonal matrix `k ∈ O(m)`. -/
def orthConj (k : Matrix.orthogonalGroup (Fin m) ℝ) (A : TauCeti.PosDefMatrix m) :
    TauCeti.PosDefMatrix m :=
  glAction (orthToGL k) A

@[simp]
theorem coe_orthConj (k : Matrix.orthogonalGroup (Fin m) ℝ) (A : TauCeti.PosDefMatrix m) :
    ((orthConj k A : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ) =
      (k : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ) *
        (k : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  simp [orthConj]

@[simp]
theorem orthConj_one (A : TauCeti.PosDefMatrix m) : orthConj 1 A = A := by
  apply posDefMatrix_ext
  simp

theorem orthConj_mul (k₁ k₂ : Matrix.orthogonalGroup (Fin m) ℝ) (A : TauCeti.PosDefMatrix m) :
    orthConj (k₁ * k₂) A = orthConj k₁ (orthConj k₂ A) := by
  apply posDefMatrix_ext
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

@[simp]
theorem orthConj_posDefOne (k : Matrix.orthogonalGroup (Fin m) ℝ) :
    orthConj k (posDefOne m) = posDefOne m := by
  rw [orthConj, ← mem_orthogonalGroup_iff_glAction_posDefOne]
  exact k.2

/-- Underlying matrix of `k⁻¹` for `k ∈ O(m)` is `kᵀ`. -/
theorem coe_inv_orthogonalGroup (k : Matrix.orthogonalGroup (Fin m) ℝ) :
    ((k⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
      (k : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  have hk1 : ((k⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *
      (k : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have hk2 : (k : Matrix (Fin m) (Fin m) ℝ) * (k : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp k.2
  calc
    ((k⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
      = ((k⁻¹ : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *
          ((k : Matrix (Fin m) (Fin m) ℝ) * (k : Matrix (Fin m) (Fin m) ℝ)ᵀ) := by
        rw [hk2, Matrix.mul_one]
    _ = (k : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
        rw [← Matrix.mul_assoc, hk1, Matrix.one_mul]

/-- Continuity of `orthConj k` on `TauCeti.PosDefMatrix m`. -/
theorem continuous_orthConj (k : Matrix.orthogonalGroup (Fin m) ℝ) :
    Continuous (orthConj k : TauCeti.PosDefMatrix m → TauCeti.PosDefMatrix m) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have h2 : Continuous (fun A : TauCeti.PosDefMatrix m ↦
      (k : Matrix (Fin m) (Fin m) ℝ) * posDefVal A * (k : Matrix (Fin m) (Fin m) ℝ)ᵀ) :=
    (continuous_const.mul continuous_posDefVal).mul continuous_const
  simpa [coe_orthConj, posDefVal] using h2

/-- Measurability of `orthConj k` on `TauCeti.PosDefMatrix m`. -/
theorem measurable_orthConj (k : Matrix.orthogonalGroup (Fin m) ℝ) :
    Measurable (orthConj k : TauCeti.PosDefMatrix m → TauCeti.PosDefMatrix m) :=
  (continuous_orthConj k).measurable

/-! ### Orthogonal invariance of random matrices and scalar expectation -/

/-- A random matrix `X` in `TauCeti.PosDefMatrix m` is **orthogonally invariant** if
`X ≟ k X kᵀ` in distribution for every `k ∈ O(m)`. -/
@[expose]
def IsOrthogonallyInvariant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → TauCeti.PosDefMatrix m) : Prop :=
  ∀ k : Matrix.orthogonalGroup (Fin m) ℝ, IdentDistrib X (fun ω ↦ orthConj k (X ω)) P P

theorem isOrthogonallyInvariant_def {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → TauCeti.PosDefMatrix m} :
    IsOrthogonallyInvariant P X ↔
      ∀ k : Matrix.orthogonalGroup (Fin m) ℝ, IdentDistrib X (fun ω ↦ orthConj k (X ω)) P P :=
  Iff.rfl

/-- A function `f` on `TauCeti.PosDefMatrix m` is **orthogonally invariant** if
`f (k A kᵀ) = f A` for all `k ∈ O(m)` and `A ∈ 𝒫_m`. -/
@[expose]
def IsOrthogonallyInvariantFn {α : Type*} (f : TauCeti.PosDefMatrix m → α) : Prop :=
  ∀ (k : Matrix.orthogonalGroup (Fin m) ℝ) (A : TauCeti.PosDefMatrix m), f (orthConj k A) = f A

/-- Helper: any real `m × m` matrix commuting with all `k ∈ O(m)` by orthogonal conjugation
`k * E * kᵀ = E` is a scalar multiple of the identity matrix `1`. -/
private theorem eq_smul_one_of_orthConj_eq {E : Matrix (Fin m) (Fin m) ℝ}
    (hE : ∀ k : Matrix.orthogonalGroup (Fin m) ℝ,
      (k : Matrix (Fin m) (Fin m) ℝ) * E * (k : Matrix (Fin m) (Fin m) ℝ)ᵀ = E) :
    ∃ c : ℝ, E = c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, Subsingleton.elim _ _⟩
  · refine ⟨E ⟨0, hm⟩ ⟨0, hm⟩, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst hij
      let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ i
      let k : Matrix.orthogonalGroup (Fin m) ℝ :=
        ⟨σ.permMatrix ℝ, Matrix.permMatrix_mem_orthogonalGroup ℝ σ⟩
      have hkE := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M ⟨0, hm⟩ ⟨0, hm⟩) (hE k)
      have hperm : ((σ.permMatrix ℝ * E * (σ.permMatrix ℝ)ᵀ) ⟨0, hm⟩ ⟨0, hm⟩) = E i i := by
        simp [σ, Equiv.Perm.permMatrix, Matrix.mul_apply, Equiv.swap_apply_eq_iff]
      rw [hperm] at hkE
      simp [hkE]
    · let k : Matrix.orthogonalGroup (Fin m) ℝ := TauCeti.orthogonalDiagonalReflection ℝ i
      have hkE := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j) (hE k)
      have hrefl : (((k : Matrix (Fin m) (Fin m) ℝ) * E *
          (k : Matrix (Fin m) (Fin m) ℝ)ᵀ) i j) = -E i j := by
        simp [k, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_mul,
          Matrix.mul_diagonal, Ne.symm hij]
      rw [hrefl] at hkE
      simp [hij]
      linarith

/-- Entrywise expectation matrix of a random matrix `X` in `TauCeti.PosDefMatrix m`. -/
def expectedMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, (X ω : Matrix (Fin m) (Fin m) ℝ) i j ∂P

@[simp]
theorem expectedMatrix_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → TauCeti.PosDefMatrix m) (i j : Fin m) :
    expectedMatrix P X i j = ∫ ω, (X ω : Matrix (Fin m) (Fin m) ℝ) i j ∂P := by
  simp [expectedMatrix]

/-- Helper: finite sum of integrable real-valued functions is integrable. -/
private theorem integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero Ω ℝ P
  | insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum := ha_int.add (ih hs_int)
    convert hsum using 1
    ext ω
    exact Finset.sum_insert ha

/-- Helper: Bochner integral commutes with finite sums over `Finset`. -/
private theorem integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := integrable_sum_finset s f hs_int
    simp only [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

/-- If `X` is an orthogonally invariant random matrix in `TauCeti.PosDefMatrix m` with integrable
matrix entries, then `𝔼(X) = c I_m` for some scalar `c : ℝ`. -/
theorem integral_eq_smul_one_of_isOrthogonallyInvariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → TauCeti.PosDefMatrix m}
    (hinv : IsOrthogonallyInvariant P X)
    (hint : ∀ i j, Integrable (fun ω ↦ (X ω : Matrix (Fin m) (Fin m) ℝ) i j) P) :
    ∃ c : ℝ, expectedMatrix P X = c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  apply eq_smul_one_of_orthConj_eq
  intro k
  ext i j
  let kM : Matrix (Fin m) (Fin m) ℝ := (k : Matrix (Fin m) (Fin m) ℝ)
  have hmeas_entry : ∀ a b,
      Measurable (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M a b) := fun a b ↦
    (measurable_pi_apply b).comp (measurable_pi_apply a)
  have hid : IdentDistrib (fun ω ↦ (X ω : Matrix (Fin m) (Fin m) ℝ) i j)
      (fun ω ↦ (orthConj k (X ω) : Matrix (Fin m) (Fin m) ℝ) i j) P P :=
    (hinv k).comp ((hmeas_entry i j).comp measurable_posDefVal)
  have hentry : ∀ ω, (orthConj k (X ω) : Matrix (Fin m) (Fin m) ℝ) i j =
      ∑ r : Fin m, ∑ s : Fin m, kM i r * (X ω : Matrix (Fin m) (Fin m) ℝ) r s * kM j s := by
    intro ω
    simp only [kM, coe_orthConj, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
      mul_assoc]
    rw [Finset.sum_comm]
  have hint_prod : ∀ r s,
      Integrable (fun ω ↦ kM i r * (X ω : Matrix (Fin m) (Fin m) ℝ) r s * kM j s) P := fun r s ↦
    ((hint r s).const_mul (kM i r)).mul_const (kM j s)
  calc
    (kM * expectedMatrix P X * kMᵀ) i j
      = ∑ r : Fin m, ∑ s : Fin m,
          kM i r * (∫ ω, (X ω : Matrix (Fin m) (Fin m) ℝ) r s ∂P) * kM j s := by
        simp only [expectedMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
    _ = ∑ r : Fin m, ∑ s : Fin m,
          ∫ ω, kM i r * (X ω : Matrix (Fin m) (Fin m) ℝ) r s * kM j s ∂P := by
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← integral_const_mul, ← integral_mul_const]
    _ = ∑ r : Fin m, ∫ ω, ∑ s : Fin m,
          kM i r * (X ω : Matrix (Fin m) (Fin m) ℝ) r s * kM j s ∂P := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← integral_sum_finset _ _ fun s _ ↦ hint_prod r s]
    _ = ∫ ω, ∑ r : Fin m, ∑ s : Fin m,
          kM i r * (X ω : Matrix (Fin m) (Fin m) ℝ) r s * kM j s ∂P := by
        rw [← integral_sum_finset _ _ fun r _ ↦
          integrable_sum_finset _ _ fun s _ ↦ hint_prod r s]
    _ = ∫ ω, (orthConj k (X ω) : Matrix (Fin m) (Fin m) ℝ) i j ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ (hentry ω).symm)
    _ = expectedMatrix P X i j := hid.integral_eq.symm

/-! ### Positive definite square root and polar decomposition -/

/-- `CFC.sqrt A` is positive definite whenever `A` is positive definite. -/
theorem posDef_cfcSqrt {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hpsd : (CFC.sqrt A).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)
  have hmul : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  refine posDef_of_re_dotProduct_pos hpsd.1 fun x hx ↦ ?_
  have hy : CFC.sqrt A *ᵥ x ≠ 0 := by
    intro hzero
    apply hx
    have hAx : A *ᵥ x = 0 := by rw [← hmul, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
    have hinv := congrArg (A⁻¹ *ᵥ ·) hAx
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetA] using hinv
  let B : Matrix (Fin m) (Fin m) ℝ := CFC.sqrt (CFC.sqrt A)
  have hBpsd : B.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (CFC.sqrt A))
  have hBmul : B * B = CFC.sqrt A := CFC.sqrt_mul_sqrt_self (CFC.sqrt A) (CFC.sqrt_nonneg A)
  have hBy : B *ᵥ x ≠ 0 := by
    intro hzero
    apply hy
    rw [← hBmul, ← Matrix.mulVec_mulVec, hzero, Matrix.mulVec_zero]
  have hpos : 0 < star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    simpa [RCLike.re_to_real] using (Matrix.PosDef.one (n := Fin m) (R := ℝ)).re_dotProduct_pos hBy
  have hrew : star x ⬝ᵥ (CFC.sqrt A *ᵥ x) = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    calc
      star x ⬝ᵥ (CFC.sqrt A *ᵥ x)
        = x ⬝ᵥ ((B * B) *ᵥ x) := by rw [star_trivial, hBmul]
      _ = x ⬝ᵥ (B *ᵥ (B *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
      _ = (x ᵥ* B) ⬝ᵥ (B *ᵥ x) := Matrix.dotProduct_mulVec x B (B *ᵥ x)
      _ = (Bᵀ *ᵥ x) ⬝ᵥ (B *ᵥ x) := by rw [← Matrix.mulVec_transpose]
      _ = star (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
            rw [star_trivial, ← Matrix.conjTranspose_eq_transpose_of_trivial, hBpsd.1.eq]
  rw [hrew]
  exact hpos

/-- Helper: `CFC.sqrt A` is symmetric (`(CFC.sqrt A)ᵀ = CFC.sqrt A`). -/
theorem transpose_cfcSqrt (A : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt A)ᵀ = CFC.sqrt A :=
  (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)).1.eq

/-- The unique positive definite square root `A^{1/2}` on `TauCeti.PosDefMatrix m`. -/
def posDefSqrt (A : TauCeti.PosDefMatrix m) : TauCeti.PosDefMatrix m :=
  mkPosDef (CFC.sqrt (A : Matrix (Fin m) (Fin m) ℝ)) (posDef_cfcSqrt A.2)

@[simp]
theorem coe_posDefSqrt (A : TauCeti.PosDefMatrix m) :
    ((posDefSqrt A : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ) =
      CFC.sqrt (A : Matrix (Fin m) (Fin m) ℝ) := by
  simp [posDefSqrt]

theorem posDefSqrt_mul_self (A : TauCeti.PosDefMatrix m) :
    (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) * (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) =
      (A : Matrix (Fin m) (Fin m) ℝ) := by
  rw [coe_posDefSqrt]
  exact CFC.sqrt_mul_sqrt_self (A : Matrix (Fin m) (Fin m) ℝ) A.2.posSemidef.nonneg

/-- Uniqueness of the positive definite square root in `TauCeti.PosDefMatrix m`. -/
theorem posDefSqrt_unique {A B : TauCeti.PosDefMatrix m}
    (h : (B : Matrix (Fin m) (Fin m) ℝ) * (B : Matrix (Fin m) (Fin m) ℝ) =
      (A : Matrix (Fin m) (Fin m) ℝ)) :
    B = posDefSqrt A := by
  obtain ⟨X, _, huniq⟩ := Matrix.PosDef.existsUnique_posSemidef_mul_mul
    (Matrix.PosDef.one (n := Fin m) (R := ℝ)) A.2.posSemidef
  have hB : (B : Matrix (Fin m) (Fin m) ℝ) = X :=
    huniq (B : Matrix (Fin m) (Fin m) ℝ) ⟨B.2.posSemidef, by simpa using h⟩
  have hS : (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) = X :=
    huniq (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)
      ⟨(posDefSqrt A).2.posSemidef, by simpa using posDefSqrt_mul_self A⟩
  exact posDefMatrix_ext (hB.trans hS.symm)

/-- Orthogonal conjugation commutes with the positive definite square root:
`(k A kᵀ)^{1/2} = k A^{1/2} kᵀ`. -/
theorem posDefSqrt_orthConj (k : Matrix.orthogonalGroup (Fin m) ℝ) (A : TauCeti.PosDefMatrix m) :
    posDefSqrt (orthConj k A) = orthConj k (posDefSqrt A) := by
  symm
  apply posDefSqrt_unique
  have hk : (k : Matrix (Fin m) (Fin m) ℝ)ᵀ * (k : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp k.2
  calc
    (orthConj k (posDefSqrt A) : Matrix (Fin m) (Fin m) ℝ) *
        (orthConj k (posDefSqrt A) : Matrix (Fin m) (Fin m) ℝ)
      = (k : Matrix (Fin m) (Fin m) ℝ) *
          ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
            ((k : Matrix (Fin m) (Fin m) ℝ)ᵀ * (k : Matrix (Fin m) (Fin m) ℝ)) *
            (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)) *
          (k : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
        simp only [coe_orthConj, Matrix.mul_assoc]
    _ = (orthConj k A : Matrix (Fin m) (Fin m) ℝ) := by
        rw [hk, Matrix.mul_one, posDefSqrt_mul_self, coe_orthConj]

/-- `posDefSqrt A` is invertible as a `GL(m, ℝ)` element. -/
def posDefSqrtGL (A : TauCeti.PosDefMatrix m) : Matrix.GeneralLinearGroup (Fin m) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)
    (posDefSqrt A).2.det_pos.ne'

@[simp]
theorem coe_posDefSqrtGL (A : TauCeti.PosDefMatrix m) :
    (posDefSqrtGL A : Matrix (Fin m) (Fin m) ℝ) = (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) := by
  simp [posDefSqrtGL]

/-- Transitivity of the `GL(m, ℝ)` action on `TauCeti.PosDefMatrix m`: for any `A, B ∈ 𝒫_m`,
choosing `g = B^{1/2} A^{-1/2}` gives `g · A = B`. -/
theorem exists_glAction_eq (A B : TauCeti.PosDefMatrix m) :
    ∃ g : Matrix.GeneralLinearGroup (Fin m) ℝ, glAction g A = B := by
  refine ⟨posDefSqrtGL B * (posDefSqrtGL A)⁻¹, ?_⟩
  apply posDefMatrix_ext
  have hAinv : (((posDefSqrtGL A)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) :
      Matrix (Fin m) (Fin m) ℝ) * (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    rw [← coe_posDefSqrtGL A, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hAinvT : (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
      (((posDefSqrtGL A)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ)ᵀ = 1 := by
    have := congrArg Matrix.transpose hAinv
    rw [Matrix.transpose_mul, transpose_coe (posDefSqrt A), Matrix.transpose_one] at this
    exact this
  calc
    (glAction (posDefSqrtGL B * (posDefSqrtGL A)⁻¹) A : Matrix (Fin m) (Fin m) ℝ)
      = (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ) *
          ((((posDefSqrtGL A)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) :
            Matrix (Fin m) (Fin m) ℝ) *
            (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)) *
          ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
            (((posDefSqrtGL A)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) :
              Matrix (Fin m) (Fin m) ℝ)ᵀ) *
          (posDefSqrt B : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
        simp only [coe_glAction, Units.val_mul, coe_posDefSqrtGL, Matrix.transpose_mul,
          ← posDefSqrt_mul_self A, Matrix.mul_assoc]
    _ = (B : Matrix (Fin m) (Fin m) ℝ) := by
        rw [hAinv, hAinvT, Matrix.mul_one, Matrix.mul_one, transpose_coe (posDefSqrt B),
          posDefSqrt_mul_self B]

/-- `Mᵀ * M` is positive definite whenever `M` is invertible. -/
theorem posDef_transpose_mul_self {M : Matrix (Fin m) (Fin m) ℝ} (hM : IsUnit M) :
    (Mᵀ * M).PosDef := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine posDef_of_re_dotProduct_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · have hy : M *ᵥ x ≠ 0 := by
      intro hzero
      apply hx
      have h1 := congrArg (M⁻¹ *ᵥ ·) hzero
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using h1
    have hpos : 0 < star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
      simpa [RCLike.re_to_real] using (Matrix.PosDef.one (n := Fin m) (R := ℝ)).re_dotProduct_pos hy
    have hrew : star x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
      calc
        star x ⬝ᵥ ((Mᵀ * M) *ᵥ x)
          = x ⬝ᵥ (Mᵀ *ᵥ (M *ᵥ x)) := by rw [star_trivial, ← Matrix.mulVec_mulVec]
        _ = (x ᵥ* Mᵀ) ⬝ᵥ (M *ᵥ x) := Matrix.dotProduct_mulVec x Mᵀ (M *ᵥ x)
        _ = star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
            rw [star_trivial, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hrew]
    exact hpos

/-- Right polar decomposition on `GL(m, ℝ)`: every `g ∈ GL(m, ℝ)` factors as `g = k (gᵀ g)^{1/2}`
for some orthogonal matrix `k ∈ O(m)`. -/
theorem exists_orthogonalGroup_mul_posDefSqrt_right (g : Matrix.GeneralLinearGroup (Fin m) ℝ) :
    ∃ k : Matrix.orthogonalGroup (Fin m) ℝ,
      (g : Matrix (Fin m) (Fin m) ℝ) =
        (k : Matrix (Fin m) (Fin m) ℝ) *
          (posDefSqrt (mkPosDef ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ *
            (g : Matrix (Fin m) (Fin m) ℝ)) (posDef_transpose_mul_self g.isUnit)) :
            Matrix (Fin m) (Fin m) ℝ) := by
  let G := mkPosDef ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ))
    (posDef_transpose_mul_self g.isUnit)
  let S := posDefSqrt G
  let Sinv : Matrix (Fin m) (Fin m) ℝ := (S : Matrix (Fin m) (Fin m) ℝ)⁻¹
  let kMat : Matrix (Fin m) (Fin m) ℝ := (g : Matrix (Fin m) (Fin m) ℝ) * Sinv
  have hdetS : IsUnit (S : Matrix (Fin m) (Fin m) ℝ).det := IsUnit.mk0 _ S.2.det_pos.ne'
  have hSinv_mul : Sinv * (S : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ hdetS
  have hmul_Sinv : (S : Matrix (Fin m) (Fin m) ℝ) * Sinv = 1 :=
    Matrix.mul_nonsing_inv _ hdetS
  have hk_orth : kMat ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hS2 : (S : Matrix (Fin m) (Fin m) ℝ) * (S : Matrix (Fin m) (Fin m) ℝ) =
        (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ) := by
      simpa [S, G] using posDefSqrt_mul_self G
    have hSinvT : Sinvᵀ = Sinv := by
      have h1 : Sinvᵀ * (S : Matrix (Fin m) (Fin m) ℝ) = 1 := by
        have := congrArg Matrix.transpose hmul_Sinv
        rw [Matrix.transpose_mul, transpose_coe S, Matrix.transpose_one] at this
        exact this
      calc
        Sinvᵀ = Sinvᵀ * ((S : Matrix (Fin m) (Fin m) ℝ) * Sinv) := by
            rw [hmul_Sinv, Matrix.mul_one]
        _ = Sinv := by
            rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    calc
      kMatᵀ * kMat
        = Sinv * ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ)) * Sinv := by
          simp [kMat, Matrix.transpose_mul, hSinvT, Matrix.mul_assoc]
      _ = (Sinv * (S : Matrix (Fin m) (Fin m) ℝ)) * ((S : Matrix (Fin m) (Fin m) ℝ) * Sinv) := by
          rw [← hS2]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hSinv_mul, hmul_Sinv, Matrix.mul_one]
  refine ⟨⟨kMat, hk_orth⟩, ?_⟩
  change (g : Matrix (Fin m) (Fin m) ℝ) = kMat * (S : Matrix (Fin m) (Fin m) ℝ)
  simp [kMat, Matrix.mul_assoc, hSinv_mul]

/-- Left polar decomposition on `GL(m, ℝ)`: every `g ∈ GL(m, ℝ)` factors as `g = (g gᵀ)^{1/2} k`
for some orthogonal matrix `k ∈ O(m)`. -/
theorem exists_posDefSqrt_mul_orthogonalGroup (g : Matrix.GeneralLinearGroup (Fin m) ℝ) :
    ∃ k : Matrix.orthogonalGroup (Fin m) ℝ,
      (g : Matrix (Fin m) (Fin m) ℝ) =
        (posDefSqrt (glAction g (posDefOne m)) : Matrix (Fin m) (Fin m) ℝ) *
          (k : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨k, hk⟩ := exists_orthogonalGroup_mul_posDefSqrt_right g
  let G := mkPosDef ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ))
    (posDef_transpose_mul_self g.isUnit)
  let R := posDefSqrt G
  have hconj : orthConj k R = posDefSqrt (glAction g (posDefOne m)) := by
    apply posDefSqrt_unique
    have hkT : (k : Matrix (Fin m) (Fin m) ℝ)ᵀ * (k : Matrix (Fin m) (Fin m) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp k.2
    have hR2 : (R : Matrix (Fin m) (Fin m) ℝ) * (R : Matrix (Fin m) (Fin m) ℝ) =
        (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ) := by
      simpa [R, G] using posDefSqrt_mul_self G
    calc
      (orthConj k R : Matrix (Fin m) (Fin m) ℝ) * (orthConj k R : Matrix (Fin m) (Fin m) ℝ)
        = (k : Matrix (Fin m) (Fin m) ℝ) *
            ((R : Matrix (Fin m) (Fin m) ℝ) *
              ((k : Matrix (Fin m) (Fin m) ℝ)ᵀ * (k : Matrix (Fin m) (Fin m) ℝ)) *
              (R : Matrix (Fin m) (Fin m) ℝ)) *
            (k : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
          simp only [coe_orthConj, Matrix.mul_assoc]
      _ = (k : Matrix (Fin m) (Fin m) ℝ) *
            ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ * (g : Matrix (Fin m) (Fin m) ℝ)) *
            (k : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
          rw [hkT, Matrix.mul_one, hR2]
      _ = ((k : Matrix (Fin m) (Fin m) ℝ) * (R : Matrix (Fin m) (Fin m) ℝ)) *
            ((k : Matrix (Fin m) (Fin m) ℝ) * (R : Matrix (Fin m) (Fin m) ℝ))ᵀ := by
          rw [← hR2]
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (glAction g (posDefOne m) : Matrix (Fin m) (Fin m) ℝ) := by
          rw [← hk]
          simp [glAction, posDefOne]
  refine ⟨k, ?_⟩
  have hkT : (k : Matrix (Fin m) (Fin m) ℝ)ᵀ * (k : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp k.2
  calc
    (g : Matrix (Fin m) (Fin m) ℝ)
      = (k : Matrix (Fin m) (Fin m) ℝ) * (R : Matrix (Fin m) (Fin m) ℝ) := hk
    _ = ((k : Matrix (Fin m) (Fin m) ℝ) * (R : Matrix (Fin m) (Fin m) ℝ) *
          (k : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (k : Matrix (Fin m) (Fin m) ℝ) := by
        simp only [Matrix.mul_assoc, hkT, Matrix.mul_one]
    _ = (posDefSqrt (glAction g (posDefOne m)) : Matrix (Fin m) (Fin m) ℝ) *
          (k : Matrix (Fin m) (Fin m) ℝ) := by
        rw [← coe_orthConj, hconj]

/-- The binary cone product `A ∘ B = A^{1/2} B A^{1/2}` on `TauCeti.PosDefMatrix m`. -/
def coneConv (A B : TauCeti.PosDefMatrix m) : TauCeti.PosDefMatrix m :=
  glAction (posDefSqrtGL A) B

@[simp]
theorem coe_coneConv (A B : TauCeti.PosDefMatrix m) :
    ((coneConv A B : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ) =
      (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) * (B : Matrix (Fin m) (Fin m) ℝ) *
        (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) := by
  simp [coneConv, coe_posDefSqrt, transpose_cfcSqrt]

@[simp]
theorem coneConv_posDefOne_left (A : TauCeti.PosDefMatrix m) :
    coneConv (posDefOne m) A = A := by
  apply posDefMatrix_ext
  have h1 : posDefSqrt (posDefOne m) = posDefOne m := by
    symm
    apply posDefSqrt_unique
    simp
  simp [h1]

@[simp]
theorem coneConv_posDefOne_right (A : TauCeti.PosDefMatrix m) :
    coneConv A (posDefOne m) = A := by
  apply posDefMatrix_ext
  rw [coe_coneConv, coe_posDefOne, Matrix.mul_one, posDefSqrt_mul_self]

/-- Helper: extract function quadratic form nonnegativity from `Matrix.PosSemidef`. -/
private theorem dotProduct_mulVec_nonneg_of_posSemidef {M : Matrix (Fin m) (Fin m) ℝ}
    (hpsd : M.PosSemidef) (x : Fin m → ℝ) : 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  simpa [RCLike.re_to_real, star_trivial] using hpsd.re_dotProduct_nonneg x

/-- Helper: positive semidefinite invertible real matrix is positive definite. -/
private theorem posDef_of_posSemidef_of_isUnit {M : Matrix (Fin m) (Fin m) ℝ}
    (hpsd : M.PosSemidef) (hM : IsUnit M) : M.PosDef := by
  refine posDef_of_re_dotProduct_pos hpsd.1 fun x hx ↦ ?_
  have hnonneg : 0 ≤ x ⬝ᵥ (M *ᵥ x) := dotProduct_mulVec_nonneg_of_posSemidef hpsd x
  rw [star_trivial]
  refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
  have hsym : Mᵀ = M := hpsd.1.eq
  have hMx : M *ᵥ x = 0 := by
    let w : Fin m → ℝ := M *ᵥ x
    have hw_nonneg : 0 ≤ w ⬝ᵥ (M *ᵥ w) := dotProduct_mulVec_nonneg_of_posSemidef hpsd w
    have hww_nonneg : 0 ≤ w ⬝ᵥ w := by
      simpa [RCLike.re_to_real, star_trivial] using
        (Matrix.PosDef.one (n := Fin m) (R := ℝ)).posSemidef.re_dotProduct_nonneg w
    have hcross : w ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (M *ᵥ w) := by
      calc
        w ⬝ᵥ (M *ᵥ x) = (w ᵥ* M) ⬝ᵥ x := Matrix.dotProduct_mulVec w M x
        _ = (Mᵀ *ᵥ w) ⬝ᵥ x := by rw [← Matrix.mulVec_transpose]
        _ = (M *ᵥ w) ⬝ᵥ x := by rw [hsym]
        _ = x ⬝ᵥ (M *ᵥ w) := dotProduct_comm _ _
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
      intro t
      have h1 := dotProduct_mulVec_nonneg_of_posSemidef hpsd (x + t • w)
      have hexp : (x + t • w) ⬝ᵥ (M *ᵥ (x + t • w)) =
          x ⬝ᵥ (M *ᵥ x) + t * (x ⬝ᵥ (M *ᵥ w)) + t * (w ⬝ᵥ (M *ᵥ x)) +
            t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hexp, ← hzero, ← hcross] at h1
      change 0 ≤ 0 + t * (w ⬝ᵥ w) + t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) at h1
      linarith
    have hww0 : w ⬝ᵥ w = 0 := by
      by_contra hne
      have hww_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne hww_nonneg (Ne.symm hne)
      let den : ℝ := w ⬝ᵥ (M *ᵥ w) + 1
      have hden_pos : 0 < den := by linarith
      have hqt := hquad (-(w ⬝ᵥ w) / den)
      have hneg : 2 * (-(w ⬝ᵥ w) / den) * (w ⬝ᵥ w) +
          (-(w ⬝ᵥ w) / den) ^ 2 * (w ⬝ᵥ (M *ᵥ w)) < 0 := by
        have hnum : -(w ⬝ᵥ w) ^ 2 * (w ⬝ᵥ (M *ᵥ w) + 2) < 0 := by
          have hsq : 0 < (w ⬝ᵥ w) ^ 2 := sq_pos_of_pos hww_pos
          have h2 : 0 < w ⬝ᵥ (M *ᵥ w) + 2 := by linarith
          nlinarith
        have hcalc : 2 * (-(w ⬝ᵥ w) / den) * (w ⬝ᵥ w) +
            (-(w ⬝ᵥ w) / den) ^ 2 * (w ⬝ᵥ (M *ᵥ w)) =
            (-(w ⬝ᵥ w) ^ 2 * (w ⬝ᵥ (M *ᵥ w) + 2)) / den ^ 2 := by
          dsimp [den]
          field_simp [hden_pos.ne']
          ring
        rw [hcalc]
        exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden_pos)
      linarith
    ext i
    by_contra hwi
    have hpos_i : 0 < w i * w i := mul_self_pos.mpr hwi
    have hle_sum : w i * w i ≤ w ⬝ᵥ w := by
      change w i * w i ≤ ∑ j : Fin m, w j * w j
      exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)
    linarith
  apply hx
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hinv := congrArg (M⁻¹ *ᵥ ·) hMx
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet] using hinv

/-- Measurability of `posDefSqrt` on `TauCeti.PosDefMatrix m`. -/
theorem measurable_posDefSqrt :
    Measurable (posDefSqrt : TauCeti.PosDefMatrix m → TauCeti.PosDefMatrix m) := by
  refine measurable_of_isClosed fun F hF ↦ ?_
  have hemb : Topology.IsEmbedding
      (posDefVal : TauCeti.PosDefMatrix m → Matrix (Fin m) (Fin m) ℝ) :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  obtain ⟨F₀, hF₀, rfl⟩ := hemb.isClosed_iff.mp hF
  have hpsd_closed : IsClosed {M : Matrix (Fin m) (Fin m) ℝ | M.PosSemidef} := by
    have heq : {M : Matrix (Fin m) (Fin m) ℝ | M.PosSemidef} =
        {M | Mᵀ = M} ∩ ⋂ x : Fin m → ℝ, {M | 0 ≤ x ⬝ᵥ (M *ᵥ x)} := by
      ext M
      constructor
      · intro hM
        exact ⟨hM.1.eq, Set.mem_iInter.mpr fun x ↦ dotProduct_mulVec_nonneg_of_posSemidef hM x⟩
      · rintro ⟨hT, hx⟩
        refine ⟨?_, fun x ↦ ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          exact hT
        · have hx' : 0 ≤ (x : Fin m → ℝ) ⬝ᵥ (M *ᵥ (x : Fin m → ℝ)) :=
            Set.mem_iInter.mp hx (x : Fin m → ℝ)
          have heq2 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * M i j * xj) =
              (x : Fin m → ℝ) ⬝ᵥ (M *ᵥ (x : Fin m → ℝ)) := by
            simp [Finsupp.sum_fintype, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
          rw [heq2]
          exact hx'
    rw [heq]
    refine (isClosed_eq (@continuous_id' (Matrix (Fin m) (Fin m) ℝ) _).matrix_transpose
      (@continuous_id' (Matrix (Fin m) (Fin m) ℝ) _)).inter
      (isClosed_iInter fun x ↦ isClosed_le continuous_const ?_)
    exact continuous_const.dotProduct
      ((@continuous_id' (Matrix (Fin m) (Fin m) ℝ) _).matrix_mulVec continuous_const)
  let box : ℕ → Set (Matrix (Fin m) (Fin m) ℝ) := fun n ↦
    Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (-(n : ℝ)) (n : ℝ)
  have hbox_compact : ∀ n : ℕ, IsCompact (box n) := fun n ↦
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let K : ℕ → Set (Matrix (Fin m) (Fin m) ℝ) := fun n ↦
    F₀ ∩ box n ∩ {M : Matrix (Fin m) (Fin m) ℝ | M.PosSemidef}
  have hK_compact : ∀ n : ℕ, IsCompact (K n) := fun n ↦
    ((hbox_compact n).inter_left hF₀).inter_right hpsd_closed
  have hsq_cont : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M * M) :=
    (@continuous_id' (Matrix (Fin m) (Fin m) ℝ) _).mul
      (@continuous_id' (Matrix (Fin m) (Fin m) ℝ) _)
  have hpre : posDefSqrt ⁻¹' (posDefVal ⁻¹' F₀) =
      posDefVal ⁻¹' (⋃ n : ℕ, (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M * M) '' K n) := by
    ext B
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, K, box, Set.mem_inter_iff]
    constructor
    · intro hB
      let M := posDefVal (posDefSqrt B)
      obtain ⟨n, hn⟩ := exists_nat_gt (∑ i : Fin m, ∑ j : Fin m, |M i j|)
      refine ⟨n, M, ⟨⟨hB, fun i _ j _ ↦ ?_⟩, (posDefSqrt B).2.posSemidef⟩, ?_⟩
      · have habs : |M i j| ≤ ∑ a : Fin m, ∑ b : Fin m, |M a b| := by
          have h1 : |M i j| ≤ ∑ b : Fin m, |M i b| :=
            Finset.single_le_sum (f := fun b : Fin m ↦ |M i b|)
              (fun b _ ↦ abs_nonneg _) (Finset.mem_univ j)
          have h2 : ∑ b : Fin m, |M i b| ≤ ∑ a : Fin m, ∑ b : Fin m, |M a b| :=
            Finset.single_le_sum (f := fun a : Fin m ↦ ∑ b : Fin m, |M a b|)
              (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg _) (Finset.mem_univ i)
          exact h1.trans h2
        exact ⟨by linarith [neg_abs_le (M i j)], by linarith [le_abs_self (M i j)]⟩
      · exact posDefSqrt_mul_self B
    · rintro ⟨n, M, ⟨⟨hMF₀, _⟩, hMpsd⟩, hMM⟩
      have hdetM : M.det ≠ 0 := by
        intro h0
        have hdetB : (posDefVal B).det = 0 := by
          rw [← hMM, Matrix.det_mul, h0, mul_zero]
        exact B.2.det_pos.ne' hdetB
      have hMpd : M.PosDef := posDef_of_posSemidef_of_isUnit hMpsd
        ((Matrix.isUnit_iff_isUnit_det M).mpr (IsUnit.mk0 _ hdetM))
      let A := mkPosDef M hMpd
      have hAB : A = posDefSqrt B := posDefSqrt_unique (by simpa [A, posDefVal] using hMM)
      rw [← hAB]
      simpa [A, posDefVal] using hMF₀
  rw [hpre]
  exact measurable_posDefVal (MeasurableSet.iUnion fun n ↦
    ((hK_compact n).image hsq_cont).isClosed.measurableSet)

/-- Measurability of `coneConv` on `TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m`. -/
theorem measurable_coneConv :
    Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦ coneConv p.1 p.2) := by
  have h1 : Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      posDefVal (posDefSqrt p.1)) :=
    measurable_posDefVal.comp (measurable_posDefSqrt.comp measurable_fst)
  have h2 : Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      posDefVal p.2) :=
    measurable_posDefVal.comp measurable_snd
  have h3 : Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      (posDefVal (posDefSqrt p.1) * posDefVal p.2) * posDefVal (posDefSqrt p.1)) :=
    (h1.mul h2).mul h1
  refine measurableEmbedding_posDefVal.measurable_comp_iff.mp ?_
  convert h3 using 1
  ext p
  simp [Function.comp, coe_coneConv, posDefVal]

private theorem posDef_diag_pos {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.PosDef) (i : Fin m) :
    0 < A i i := by
  have hne : (Pi.single i (1 : ℝ) : Fin m → ℝ) ≠ 0 := by
    intro h
    have h1 : (Pi.single i (1 : ℝ) : Fin m → ℝ) i = 0 := congrFun h i
    simp at h1
  have hq := hA.re_dotProduct_pos hne
  simpa [RCLike.re_to_real, star_trivial, Matrix.mulVec, dotProduct, Pi.single_apply] using hq

/-- If `X` takes values in `TauCeti.PosDefMatrix m` (`0 < m`) on a probability space `(Ω, P)` with
integrable `(0, 0)`-entry and `𝔼(X) = c I_m`, then `c > 0` (`main.tex`, line 188). -/
theorem smul_one_pos_of_expectedMatrix_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → TauCeti.PosDefMatrix m}
    (hm : 0 < m)
    (hint00 : Integrable (fun ω ↦ (X ω : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ ⟨0, hm⟩) P)
    {c : ℝ} (hc : expectedMatrix P X = c • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    0 < c := by
  have hpos_ae : ∀ ω, 0 < (X ω : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ ⟨0, hm⟩ :=
    fun ω ↦ posDef_diag_pos (X ω).2 ⟨0, hm⟩
  have hint_pos : 0 < ∫ ω, (X ω : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ ⟨0, hm⟩ ∂P := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun ω ↦ (hpos_ae ω).le) hint00]
    have hsupp : Function.support
        (fun ω ↦ (X ω : Matrix (Fin m) (Fin m) ℝ) ⟨0, hm⟩ ⟨0, hm⟩) = Set.univ := by
      ext ω
      simp [(hpos_ae ω).ne']
    rw [hsupp]
    simp
  have hc_eq : expectedMatrix P X ⟨0, hm⟩ ⟨0, hm⟩ = c := by
    rw [hc]
    simp
  rw [← hc_eq, expectedMatrix_apply]
  exact hint_pos

/-- If `X` is an orthogonally invariant random matrix in `TauCeti.PosDefMatrix m` (`0 < m`) on a
probability space `(Ω, P)` with integrable matrix entries, then `𝔼(X) = c I_m` for some strictly
positive constant `c > 0` (`main.tex`, line 188). -/
theorem exists_pos_smul_one_of_isOrthogonallyInvariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → TauCeti.PosDefMatrix m}
    (hm : 0 < m) (hinv : IsOrthogonallyInvariant P X)
    (hint : ∀ i j, Integrable (fun ω ↦ (X ω : Matrix (Fin m) (Fin m) ℝ) i j) P) :
    ∃ c : ℝ, 0 < c ∧ expectedMatrix P X = c • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨c, hc⟩ := integral_eq_smul_one_of_isOrthogonallyInvariant hinv hint
  exact ⟨c, smul_one_pos_of_expectedMatrix_eq hm (hint ⟨0, hm⟩ ⟨0, hm⟩) hc, hc⟩

end Papers.arxiv_2206_10138
