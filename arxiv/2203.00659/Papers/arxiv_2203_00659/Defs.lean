module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "Generalized Hanson-Wright
   Inequality for Random Tensors", arXiv:2203.00659, https://arxiv.org/abs/2203.00659. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Tensor Definitions for Generalized Hanson-Wright Inequality

Core mathematical definitions from Section 2 and Section 3.1 of *Generalized Hanson-Wright
Inequality for Random Tensors* (`arXiv:2203.00659v2`), built over canonical `Mathlib` matrices
via mode-index unfolding, `PaperLib` extremal eigenvalues, and `TauCeti` Ky Fan singular-value
sums.

## Main declarations

* `Papers.arxiv_2203_00659.ModeIdx`, `Papers.arxiv_2203_00659.EinsteinTensor`: multi-index
  tuples and complex/real Einstein-product tensors realized as canonical unfolded matrices.
* `Papers.arxiv_2203_00659.zeroTensor`, `Papers.arxiv_2203_00659.identityTensor`,
  `Papers.arxiv_2203_00659.tensorConjTranspose`, `Papers.arxiv_2203_00659.IsHermitianTensor`,
  `Papers.arxiv_2203_00659.IsUnitaryTensor`, `Papers.arxiv_2203_00659.IsTensorInverse`.
* `Papers.arxiv_2203_00659.tensorInner`, `Papers.arxiv_2203_00659.tensorFrobeniusNorm`,
  `Papers.arxiv_2203_00659.tensorSingularValues`, `Papers.arxiv_2203_00659.kyFanNorm`,
  `Papers.arxiv_2203_00659.tensorLambdaMax`, `Papers.arxiv_2203_00659.tensorPolyEval`,
  `Papers.arxiv_2203_00659.tensorXi`.
* `Papers.arxiv_2203_00659.tensorQuadForm`, `Papers.arxiv_2203_00659.diagTensorTerm`,
  `Papers.arxiv_2203_00659.couplingTensorTerm`.

## Source correspondence

`Gen_HW_E_Prod_v2.tex` (`arXiv:2203.00659v2`):
* Eq. `\eqref{eq: tensor addition definition}` and `\eqref{eq: Einstein product definition}`:
  addition `+` and multiplication `*` on `EinsteinTensor`.
* Definition `\ref{def: zero tensor}`: `zeroTensor`.
* Definition `\ref{def: identity tensor}`: `identityTensor`.
* Definition `\ref{def: tensor conjugate transpose}`: `tensorConjTranspose`, `IsHermitianTensor`.
* Definition `\ref{def: unitary tensor}`: `IsUnitaryTensor`.
* Definition `\ref{def: inverse of a tensor}`: `IsTensorInverse`.
* Eq. `\eqref{eq: tensor trace def}`, `\eqref{eq: tensor inner product def}`,
  `\eqref{eq:Frobenius norm}`: `Matrix.trace`, `tensorInner`, `tensorFrobeniusNorm`.
* Eq. `\eqref{eq:Ky Fan k-norm def}`: `tensorSingularValues`, `kyFanNorm`.
* Eq. `\eqref{eq:abbr of sigma 1 of a random tensor}`: `tensorXi`.
* Eq. `\eqref{eq:quadratic form diag sum and coupling sum}`, `\eqref{eq:diagonal tensor sum}`,
  `\eqref{eq:nondiagonal tensor sum}`: `tensorQuadForm`, `diagTensorTerm`, `couplingTensorTerm`.

## Formalization notes

See `Papers/arxiv-2203.00659/README.md` (`## Formalization Notes` and `## Refuted Key Results`). In
Eq. `\eqref{eq:abbr of sigma 1 of a random tensor}`, the imaginary-part centered random tensor is
written as `(\mathcal{X} - \mathcal{X}^*) / 2` while called a real tensor; `tensorXi` uses the
real imaginary-part entries `(X ω i j).im` matching the intended
`(\mathcal{X} - \mathcal{X}^*) / (2 \iota)` matrix.
-/

public section

namespace Papers.arxiv_2203_00659

open scoped Matrix

/-- Multi-index tuple for `M` tensor modes with dimensions `I : Fin M → ℕ`. -/
abbrev ModeIdx {M : ℕ} (I : Fin M → ℕ) : Type := (a : Fin M) → Fin (I a)

/-- Order-`(M + N)` tensor over `𝕜` with mode dimensions `I` and `J`, realized by mode unfolding
as a canonical `Mathlib` matrix. -/
abbrev EinsteinTensor {M N : ℕ} (I : Fin M → ℕ) (J : Fin N → ℕ) (𝕜 : Type*) : Type _ :=
  Matrix (ModeIdx I) (ModeIdx J) 𝕜

section BasicTensorDefs

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ} {𝕜 : Type*}

/-- Zero tensor (`def: zero tensor`): all entries equal `0`. -/
def zeroTensor [Zero 𝕜] (I : Fin M → ℕ) (J : Fin N → ℕ) : EinsteinTensor I J 𝕜 := 0

/-- Definitional expansion of `zeroTensor`. -/
theorem zeroTensor_def [Zero 𝕜] (I : Fin M → ℕ) (J : Fin N → ℕ) :
    (zeroTensor I J : EinsteinTensor I J 𝕜) = 0 := by rfl

/-- Entrywise evaluation of `zeroTensor`. -/
@[simp, grind =]
theorem zeroTensor_apply [Zero 𝕜] (i : ModeIdx I) (j : ModeIdx J) :
    (zeroTensor I J : EinsteinTensor I J 𝕜) i j = 0 := by simp [zeroTensor_def]

/-- Identity tensor (`def: identity tensor`): `∏ k, δ_{i_k, j_k}`. -/
def identityTensor [Zero 𝕜] [One 𝕜] (I : Fin M → ℕ) : EinsteinTensor I I 𝕜 := 1

/-- Definitional expansion of `identityTensor`. -/
theorem identityTensor_def [Zero 𝕜] [One 𝕜] (I : Fin M → ℕ) :
    (identityTensor I : EinsteinTensor I I 𝕜) = 1 := by rfl

/-- Entrywise evaluation of `identityTensor`. -/
@[simp, grind =]
theorem identityTensor_apply [Zero 𝕜] [One 𝕜] (i j : ModeIdx I) :
    (identityTensor I : EinsteinTensor I I 𝕜) i j = if i = j then 1 else 0 := by
  simp [identityTensor_def, Matrix.one_apply]

/-- Conjugate transpose `Xᴴ` of a tensor (`def: tensor conjugate transpose`). -/
def tensorConjTranspose [Star 𝕜] (X : EinsteinTensor I J 𝕜) : EinsteinTensor J I 𝕜 := Xᴴ

/-- Definitional expansion of `tensorConjTranspose`. -/
theorem tensorConjTranspose_def [Star 𝕜] (X : EinsteinTensor I J 𝕜) :
    tensorConjTranspose X = Xᴴ := by rfl

/-- Entrywise evaluation of `tensorConjTranspose`. -/
@[simp, grind =]
theorem tensorConjTranspose_apply [Star 𝕜] (X : EinsteinTensor I J 𝕜)
    (j : ModeIdx J) (i : ModeIdx I) :
    tensorConjTranspose X j i = star (X i j) := by simp [tensorConjTranspose_def]

/-- A square tensor is Hermitian (`def: tensor conjugate transpose`) iff `Xᴴ = X`. -/
def IsHermitianTensor [Star 𝕜] (X : EinsteinTensor I I 𝕜) : Prop := X.IsHermitian

/-- Definitional expansion of `IsHermitianTensor`. -/
theorem isHermitianTensor_def [Star 𝕜] (X : EinsteinTensor I I 𝕜) :
    IsHermitianTensor X = X.IsHermitian := by rfl

/-- Equivalence characterization of `IsHermitianTensor`. -/
@[simp, grind =]
theorem isHermitianTensor_iff [Star 𝕜] (X : EinsteinTensor I I 𝕜) :
    IsHermitianTensor X ↔ X.IsHermitian := by rw [isHermitianTensor_def]

/-- A square complex tensor `U` is unitary (`def: unitary tensor`) iff `Uᴴ * U = 1` and
`U * Uᴴ = 1`. -/
def IsUnitaryTensor (U : EinsteinTensor I I ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (ModeIdx I) ℂ

/-- Definitional expansion of `IsUnitaryTensor`. -/
theorem isUnitaryTensor_def (U : EinsteinTensor I I ℂ) :
    IsUnitaryTensor U = (U ∈ Matrix.unitaryGroup (ModeIdx I) ℂ) := by rfl

/-- Equivalence characterization of `IsUnitaryTensor`. -/
@[simp, grind =]
theorem isUnitaryTensor_iff (U : EinsteinTensor I I ℂ) :
    IsUnitaryTensor U ↔ U ∈ Matrix.unitaryGroup (ModeIdx I) ℂ := by rw [isUnitaryTensor_def]

/-- `Y` is the Einstein-product inverse of `X` (`def: inverse of a tensor`). -/
def IsTensorInverse (X Y : EinsteinTensor I I ℂ) : Prop :=
  Y * X = 1 ∧ X * Y = 1

/-- Definitional expansion of `IsTensorInverse`. -/
theorem isTensorInverse_def (X Y : EinsteinTensor I I ℂ) :
    IsTensorInverse X Y = (Y * X = 1 ∧ X * Y = 1) := by rfl

/-- Equivalence characterization of `IsTensorInverse`. -/
@[simp, grind =]
theorem isTensorInverse_iff (X Y : EinsteinTensor I I ℂ) :
    IsTensorInverse X Y ↔ Y * X = 1 ∧ X * Y = 1 := by rw [isTensorInverse_def]

end BasicTensorDefs

section InnerAndNorms

variable {M N : ℕ} {I : Fin M → ℕ} {J : Fin N → ℕ}

/-- Tensor inner product `⟨X, Y⟩ = Tr(Xᴴ ⋆ Y)`. -/
def tensorInner (X Y : EinsteinTensor I J ℂ) : ℂ := (Xᴴ * Y).trace

/-- Definitional expansion of `tensorInner`. -/
theorem tensorInner_def (X Y : EinsteinTensor I J ℂ) :
    tensorInner X Y = (Xᴴ * Y).trace := by rfl

/-- Entrywise expansion of `tensorInner`. -/
theorem tensorInner_eq_sum (X Y : EinsteinTensor I J ℂ) :
    tensorInner X Y = ∑ i : ModeIdx I, ∑ j : ModeIdx J, star (X i j) * Y i j := by
  simp only [tensorInner_def, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

/-- Frobenius norm `‖X‖_F = √⟨X, X⟩`. -/
noncomputable def tensorFrobeniusNorm (X : EinsteinTensor I J ℂ) : ℝ :=
  Real.sqrt (RCLike.re (tensorInner X X))

/-- Definitional expansion of `tensorFrobeniusNorm`. -/
theorem tensorFrobeniusNorm_def (X : EinsteinTensor I J ℂ) :
    tensorFrobeniusNorm X = Real.sqrt (RCLike.re (tensorInner X X)) := by rfl

/-- Singular values `σ_i(A)` of a complex tensor `A`, ordered nonincreasingly (`0`-indexed). -/
noncomputable def tensorSingularValues (A : EinsteinTensor I J ℂ) : ℕ →₀ ℝ :=
  A.toEuclideanLin.singularValues

/-- Definitional expansion of `tensorSingularValues`. -/
theorem tensorSingularValues_def (A : EinsteinTensor I J ℂ) :
    tensorSingularValues A = A.toEuclideanLin.singularValues := by rfl

/-- Pointwise evaluation of `tensorSingularValues`. -/
@[simp, grind =]
theorem tensorSingularValues_apply (A : EinsteinTensor I J ℂ) (i : ℕ) :
    tensorSingularValues A i = A.toEuclideanLin.singularValues i := by rfl

/-- Ky Fan `k`-norm `‖A‖_{(k)} = ∑_{i < k} σ_i(A)` of a complex tensor `A`. -/
noncomputable def kyFanNorm (k : ℕ) (A : EinsteinTensor I J ℂ) : ℝ :=
  A.toEuclideanLin.kyFanSum k

/-- Definitional expansion of `kyFanNorm`. -/
theorem kyFanNorm_def (k : ℕ) (A : EinsteinTensor I J ℂ) :
    kyFanNorm k A = A.toEuclideanLin.kyFanSum k := by rfl

/-- Sum formula for `kyFanNorm`. -/
theorem kyFanNorm_eq_sum (k : ℕ) (A : EinsteinTensor I J ℂ) :
    kyFanNorm k A = ∑ i ∈ Finset.range k, tensorSingularValues A i := by
  simp [kyFanNorm_def, tensorSingularValues_def, LinearMap.kyFanSum_def]

/-- Largest Hermitian eigenvalue `λ_max(A)` of a Hermitian square tensor `A` (with `0` default
outside the intended Hermitian nonempty domain). -/
noncomputable def tensorLambdaMax (A : EinsteinTensor I I ℂ) : ℝ :=
  @dite ℝ (A.IsHermitian ∧ Nonempty (ModeIdx I)) (Classical.propDecidable _)
    (fun h ↦ have : Nonempty (ModeIdx I) := h.2; h.1.maxEigenvalue)
    (fun _ ↦ 0)

/-- Definitional expansion of `tensorLambdaMax`. -/
theorem tensorLambdaMax_def (A : EinsteinTensor I I ℂ) :
    tensorLambdaMax A =
      @dite ℝ (A.IsHermitian ∧ Nonempty (ModeIdx I)) (Classical.propDecidable _)
        (fun h ↦ have : Nonempty (ModeIdx I) := h.2; h.1.maxEigenvalue)
        (fun _ ↦ 0) := by rfl

/-- Formula for `tensorLambdaMax` on a nonempty Hermitian tensor. -/
@[simp]
theorem tensorLambdaMax_of_isHermitian [hne : Nonempty (ModeIdx I)] {A : EinsteinTensor I I ℂ}
    (hA : A.IsHermitian) :
    tensorLambdaMax A = hA.maxEigenvalue := by
  simp [tensorLambdaMax_def, hA, hne]

/-- Real polynomial `f(x) = ∑_{j=0}^m a_j x^j` evaluated on a square complex tensor `H`. -/
noncomputable def tensorPolyEval {m : ℕ} (a : Fin (m + 1) → ℝ)
    (H : EinsteinTensor I I ℂ) : EinsteinTensor I I ℂ :=
  ∑ j : Fin (m + 1), (a j : ℂ) • H ^ (j : ℕ)

/-- Definitional expansion of `tensorPolyEval`. -/
theorem tensorPolyEval_def {m : ℕ} (a : Fin (m + 1) → ℝ) (H : EinsteinTensor I I ℂ) :
    tensorPolyEval a H = ∑ j : Fin (m + 1), (a j : ℂ) • H ^ (j : ℕ) := by rfl

/-- Centered real-part and imaginary-part deviation parameter `Ξ(X)` from
Eq. `\eqref{eq:abbr of sigma 1 of a random tensor}`. -/
noncomputable def tensorXi {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (X : Ω → EinsteinTensor I I ℂ) : ℝ :=
  let x : ModeIdx I → ModeIdx I → Ω → ℝ :=
    fun i j ω ↦ (X ω i j).re - ∫ ω', (X ω' i j).re ∂P
  let y : ModeIdx I → ModeIdx I → Ω → ℝ :=
    fun i j ω ↦ (X ω i j).im - ∫ ω', (X ω' i j).im ∂P
  (⨆ i : ModeIdx I, Real.sqrt (∑ j : ModeIdx I, ∫ ω, x i j ω ^ 2 ∂P)) +
    (⨆ j : ModeIdx I, Real.sqrt (∑ i : ModeIdx I, ∫ ω, x i j ω ^ 2 ∂P)) +
    (∑ i : ModeIdx I, ∑ j : ModeIdx I, ∫ ω, x i j ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) +
    (⨆ i : ModeIdx I, Real.sqrt (∑ j : ModeIdx I, ∫ ω, y i j ω ^ 2 ∂P)) +
    (⨆ j : ModeIdx I, Real.sqrt (∑ i : ModeIdx I, ∫ ω, y i j ω ^ 2 ∂P)) +
    (∑ i : ModeIdx I, ∑ j : ModeIdx I, ∫ ω, y i j ω ^ 4 ∂P) ^ ((1 : ℝ) / 4)

/-- Definitional expansion of `tensorXi`. -/
theorem tensorXi_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (X : Ω → EinsteinTensor I I ℂ) :
    tensorXi P X =
      let x : ModeIdx I → ModeIdx I → Ω → ℝ :=
        fun i j ω ↦ (X ω i j).re - ∫ ω', (X ω' i j).re ∂P
      let y : ModeIdx I → ModeIdx I → Ω → ℝ :=
        fun i j ω ↦ (X ω i j).im - ∫ ω', (X ω' i j).im ∂P
      (⨆ i : ModeIdx I, Real.sqrt (∑ j : ModeIdx I, ∫ ω, x i j ω ^ 2 ∂P)) +
        (⨆ j : ModeIdx I, Real.sqrt (∑ i : ModeIdx I, ∫ ω, x i j ω ^ 2 ∂P)) +
        (∑ i : ModeIdx I, ∑ j : ModeIdx I, ∫ ω, x i j ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) +
        (⨆ i : ModeIdx I, Real.sqrt (∑ j : ModeIdx I, ∫ ω, y i j ω ^ 2 ∂P)) +
        (⨆ j : ModeIdx I, Real.sqrt (∑ i : ModeIdx I, ∫ ω, y i j ω ^ 2 ∂P)) +
        (∑ i : ModeIdx I, ∑ j : ModeIdx I, ∫ ω, y i j ω ^ 4 ∂P) ^ ((1 : ℝ) / 4) := by rfl

end InnerAndNorms

section QuadraticFormPartition

variable {M n : ℕ} {I : Fin M → ℕ}

/-- Block quadratic form `Xᵀ A X := ∑_{i,j} X_i ⋆ A_{i,j} ⋆ X_j` of Hermitian tensors `X_i`. -/
def tensorQuadForm (X : Fin n → EinsteinTensor I I ℂ)
    (A : Fin n → Fin n → EinsteinTensor I I ℂ) : EinsteinTensor I I ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, X i * A i j * X j

/-- Definitional expansion of `tensorQuadForm`. -/
theorem tensorQuadForm_def (X : Fin n → EinsteinTensor I I ℂ)
    (A : Fin n → Fin n → EinsteinTensor I I ℂ) :
    tensorQuadForm X A = ∑ i : Fin n, ∑ j : Fin n, X i * A i j * X j := by rfl

/-- Diagonal block term `D_i = X_i ⋆ A_{i,i} ⋆ X_i`. -/
def diagTensorTerm (X : Fin n → EinsteinTensor I I ℂ)
    (A : Fin n → Fin n → EinsteinTensor I I ℂ) (i : Fin n) : EinsteinTensor I I ℂ :=
  X i * A i i * X i

/-- Definitional expansion of `diagTensorTerm`. -/
theorem diagTensorTerm_def (X : Fin n → EinsteinTensor I I ℂ)
    (A : Fin n → Fin n → EinsteinTensor I I ℂ) (i : Fin n) :
    diagTensorTerm X A i = X i * A i i * X i := by rfl

/-- Off-diagonal coupling term `C_{(i, j)} = X_i ⋆ A_{i,j} ⋆ X_j` for `i ≠ j`. -/
def couplingTensorTerm (X : Fin n → EinsteinTensor I I ℂ)
    (A : Fin n → Fin n → EinsteinTensor I I ℂ)
    (p : { p : Fin n × Fin n // p.1 ≠ p.2 }) : EinsteinTensor I I ℂ :=
  X p.1.1 * A p.1.1 p.1.2 * X p.1.2

/-- Definitional expansion of `couplingTensorTerm`. -/
theorem couplingTensorTerm_def (X : Fin n → EinsteinTensor I I ℂ)
    (A : Fin n → Fin n → EinsteinTensor I I ℂ)
    (p : { p : Fin n × Fin n // p.1 ≠ p.2 }) :
    couplingTensorTerm X A p = X p.1.1 * A p.1.1 p.1.2 * X p.1.2 := by rfl

end QuadraticFormPartition

end Papers.arxiv_2203_00659
