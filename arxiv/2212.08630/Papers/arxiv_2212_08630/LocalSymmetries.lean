module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v2), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08630.ExternalTensor
public import Papers.arxiv_2212_08630.Features
public import Papers.arxiv_2212_08630.Biases
public import Papers.arxiv_2212_08630.SpanningOrthogonal
public import Papers.arxiv_2212_08630.SpanningSymplectic
public import Papers.arxiv_2212_08630.SpanningSpecialOrthogonal

/-!
# Equivariance to Local Symmetries

This module formalizes Section 8 (Eqs. (40)–(43)) of Edward Pearce-Crump, *"Brauer's Group
Equivariant Neural Networks"* (`arXiv:2212.08630v2`), constructing the classical-group
local-symmetry spanning map `⨂_r Θ_{k_r, n_r}^{l_r}` onto
`Hom_{∏_r G(n_r)}(⨂_r (ℝ^{n_r})^{⊗ k_r}, ⨂_r (ℝ^{n_r})^{⊗ l_r})`, the `p`-fold Kronecker product
of diagram matrices, basis bijectivity in the Lehrer–Zhang / automatic-promotion regime, and the
feature and bias extensions for local symmetries.

## Main declarations

* `Papers.arxiv_2212_08630.ClassicalFactorTag`, `Papers.arxiv_2212_08630.factorGroup`,
  `Papers.arxiv_2212_08630.factorTensorRep`, `Papers.arxiv_2212_08630.factorDiagramSpace`,
  `Papers.arxiv_2212_08630.factorSpanningMap`: unified classical-group factor interface for
  $O(n)$, $Sp(2m)$, and $SO(n)$.
* `Papers.arxiv_2212_08630.matrixPiKronecker`, `Papers.arxiv_2212_08630.toLocalTensorMatrix`,
  `Papers.arxiv_2212_08630.localSymmetrySpanningMap`,
  `Papers.arxiv_2212_08630.localSymmetrySpanningMap_surjective`,
  `Papers.arxiv_2212_08630.toLocalTensorMatrix_localSymmetrySpanningMap_tprod`,
  `Papers.arxiv_2212_08630.span_localSymmetryDiagramMatrix_eq`,
  `Papers.arxiv_2212_08630.localSymmetrySpanningMap_bijective`: local-symmetry spanning and basis
  theorems (Section 8).
* `Papers.arxiv_2212_08630.span_localSymmetryFeatureDiagramHom_eq`,
  `Papers.arxiv_2212_08630.span_localSymmetryBiasVector_eq`: extensions of local-symmetry
  intertwiners to features and biases (Section 8).

## Source correspondence

* Section 8 (Eqs. (40)–(43)) of `arXiv:2212.08630v2`: `ClassicalFactorTag`,
  `localSymmetrySpanningMap`, `localSymmetrySpanningMap_surjective`,
  `toLocalTensorMatrix_localSymmetrySpanningMap_tprod`, `span_localSymmetryFeatureDiagramHom_eq`,
  `span_localSymmetryBiasVector_eq`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-- Classical group factor tag for a local symmetry factor `G(n_r) ∈ {O(n), Sp(2m), SO(n)}`. -/
inductive ClassicalFactorTag : Type
  | orthogonal (n : ℕ)
  | symplectic (m : ℕ)
  | specialOrthogonal (n : ℕ)
  deriving DecidableEq

/-- Classical matrix group associated with a `ClassicalFactorTag`. -/
abbrev factorGroup : ClassicalFactorTag → Type
  | .orthogonal n => Matrix.orthogonalGroup (Fin n) ℝ
  | .symplectic m => Matrix.symplecticGroup (Fin m) ℝ
  | .specialOrthogonal n => Matrix.specialOrthogonalGroup (Fin n) ℝ

instance instGroupFactorGroup : ∀ tag : ClassicalFactorTag, Group (factorGroup tag)
  | .orthogonal _ => inferInstance
  | .symplectic _ => inferInstance
  | .specialOrthogonal _ => inferInstance

/-- Underlying coordinate index type `Fin n` or `Fin m ⊕ Fin m` for a `ClassicalFactorTag`. -/
abbrev factorIndex : ClassicalFactorTag → Type
  | .orthogonal n => Fin n
  | .symplectic m => Fin m ⊕ Fin m
  | .specialOrthogonal n => Fin n

instance instFintypeFactorIndex : ∀ tag : ClassicalFactorTag, Fintype (factorIndex tag)
  | .orthogonal _ => inferInstance
  | .symplectic _ => inferInstance
  | .specialOrthogonal _ => inferInstance

instance instDecidableEqFactorIndex :
    ∀ tag : ClassicalFactorTag, DecidableEq (factorIndex tag)
  | .orthogonal _ => inferInstance
  | .symplectic _ => inferInstance
  | .specialOrthogonal _ => inferInstance

/-- Tensor-power representation on `⨂[ℝ]^k (factorIndex tag → ℝ)` for a `ClassicalFactorTag`. -/
noncomputable def factorTensorRep :
    ∀ (tag : ClassicalFactorTag) (k : ℕ),
      Representation ℝ (factorGroup tag) (⨂[ℝ]^k (factorIndex tag → ℝ))
  | .orthogonal n, k => orthogonalTensorRep n k
  | .symplectic m, k => symplecticTensorRep m k
  | .specialOrthogonal n, k => specialOrthogonalTensorRep n k

/-- Diagram index type (`BrauerDiagramKL` or `BrauerDiagramKL ⊕ BrauerGroodDiagram`). -/
abbrev factorDiagramIndex : ClassicalFactorTag → ℕ → ℕ → Type
  | .orthogonal _, k, l => BrauerDiagramKL k l
  | .symplectic _, k, l => BrauerDiagramKL k l
  | .specialOrthogonal n, k, l => BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n

instance instFintypeFactorDiagramIndex :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ), Fintype (factorDiagramIndex tag k l)
  | .orthogonal _, _, _ => inferInstance
  | .symplectic _, _, _ => inferInstance
  | .specialOrthogonal _, _, _ => inferInstance

instance instDecidableEqFactorDiagramIndex :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ), DecidableEq (factorDiagramIndex tag k l)
  | .orthogonal _, _, _ => inferInstance
  | .symplectic _, _, _ => inferInstance
  | .specialOrthogonal _, _, _ => inferInstance

/-- Diagram vector space `A_k^l(n)` (`BrauerSpace` or `BrauerGroodSpace`). -/
abbrev factorDiagramSpace : ClassicalFactorTag → ℕ → ℕ → Type
  | .orthogonal n, k, l => BrauerSpace k l n
  | .symplectic m, k, l => BrauerSpace k l (2 * m)
  | .specialOrthogonal n, k, l => BrauerGroodSpace k l n

instance instAddCommGroupFactorDiagramSpace :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ), AddCommGroup (factorDiagramSpace tag k l)
  | .orthogonal _, _, _ => inferInstance
  | .symplectic _, _, _ => inferInstance
  | .specialOrthogonal _, _, _ => inferInstance

instance instModuleFactorDiagramSpace :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ), Module ℝ (factorDiagramSpace tag k l)
  | .orthogonal _, _, _ => inferInstance
  | .symplectic _, _, _ => inferInstance
  | .specialOrthogonal _, _, _ => inferInstance

instance instFiniteDimensionalFactorDiagramSpace :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ), Module.Finite ℝ (factorDiagramSpace tag k l)
  | .orthogonal _, _, _ => inferInstance
  | .symplectic _, _, _ => inferInstance
  | .specialOrthogonal _, _, _ => inferInstance

/-- Standard diagram basis of `factorDiagramSpace tag k l`. -/
noncomputable def factorDiagramBasis :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ),
      Module.Basis (factorDiagramIndex tag k l) ℝ (factorDiagramSpace tag k l)
  | .orthogonal n, k, l => brauerDiagramBasis k l n
  | .symplectic m, k, l => brauerDiagramBasis k l (2 * m)
  | .specialOrthogonal n, k, l => brauerGroodDiagramBasis k l n

/-- Diagram matrix `E_β`, `F_β`, or `H_α` for a `ClassicalFactorTag`. -/
noncomputable def factorDiagramMatrix :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ),
      factorDiagramIndex tag k l → Matrix (Fin l → factorIndex tag) (Fin k → factorIndex tag) ℝ
  | .orthogonal n, k, l => orthogonalDiagramMatrix n k l
  | .symplectic m, k, l => symplecticDiagramMatrix m k l
  | .specialOrthogonal n, k, l =>
    Sum.elim (orthogonalDiagramMatrix n k l) (groodDiagramMatrix n k l)

@[simp]
theorem factorDiagramMatrix_orthogonal (n k l : ℕ) (β : BrauerDiagramKL k l) :
    factorDiagramMatrix (.orthogonal n) k l β = orthogonalDiagramMatrix n k l β := by rfl

@[simp]
theorem factorDiagramMatrix_symplectic (m k l : ℕ) (β : BrauerDiagramKL k l) :
    factorDiagramMatrix (.symplectic m) k l β = symplecticDiagramMatrix m k l β := by rfl

@[simp]
theorem factorDiagramMatrix_specialOrthogonal_inl (n k l : ℕ) (β : BrauerDiagramKL k l) :
    factorDiagramMatrix (.specialOrthogonal n) k l (Sum.inl β) =
      orthogonalDiagramMatrix n k l β := by rfl

@[simp]
theorem factorDiagramMatrix_specialOrthogonal_inr (n k l : ℕ) (α : BrauerGroodDiagram k l n) :
    factorDiagramMatrix (.specialOrthogonal n) k l (Sum.inr α) =
      groodDiagramMatrix n k l α := by rfl

/-- Diagram intertwining homomorphism for a `ClassicalFactorTag`. -/
noncomputable def factorDiagramHom :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ),
      factorDiagramIndex tag k l →
        Representation.IntertwiningMap (factorTensorRep tag k) (factorTensorRep tag l)
  | .orthogonal n, k, l => orthogonalDiagramHom n k l
  | .symplectic m, k, l => symplecticDiagramHom m k l
  | .specialOrthogonal n, k, l =>
    Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l)

/-- Single-factor diagram spanning map `Θ_{k,n}^l`. -/
noncomputable def factorSpanningMap :
    ∀ (tag : ClassicalFactorTag) (k l : ℕ),
      factorDiagramSpace tag k l →ₗ[ℝ]
        Representation.IntertwiningMap (factorTensorRep tag k) (factorTensorRep tag l)
  | .orthogonal n, k, l => orthogonalSpanningMap n k l
  | .symplectic m, k, l => symplecticSpanningMap m k l
  | .specialOrthogonal n, k, l => specialOrthogonalSpanningMap n k l

theorem factorSpanningMap_basis (tag : ClassicalFactorTag) (k l : ℕ)
    (d : factorDiagramIndex tag k l) :
    factorSpanningMap tag k l (factorDiagramBasis tag k l d) = factorDiagramHom tag k l d := by
  cases tag with
  | orthogonal n => exact orthogonalSpanningMap_basis n k l d
  | symplectic m => exact symplecticSpanningMap_basis m k l d
  | specialOrthogonal n =>
    rcases d with β | α
    · exact specialOrthogonalSpanningMap_basis_inl n k l β
    · exact specialOrthogonalSpanningMap_basis_inr n k l α

theorem toTensorMatrix_factorDiagramHom (tag : ClassicalFactorTag) (k l : ℕ)
    (d : factorDiagramIndex tag k l) :
    toTensorMatrix (factorIndex tag) k l (factorDiagramHom tag k l d).toLinearMap =
      factorDiagramMatrix tag k l d := by
  cases tag with
  | orthogonal n => exact toTensorMatrix_orthogonalDiagramHom n k l d
  | symplectic m => exact toTensorMatrix_symplecticDiagramHom m k l d
  | specialOrthogonal n =>
    rcases d with β | α
    · exact toTensorMatrix_specialOrthogonalBrauerHom n k l β
    · exact toTensorMatrix_groodDiagramHom n k l α

theorem factorSpanningMap_surjective (tag : ClassicalFactorTag) (k l : ℕ) :
    Function.Surjective (factorSpanningMap tag k l) := by
  cases tag with
  | orthogonal n => exact orthogonalSpanningMap_surjective n k l
  | symplectic m => exact symplecticSpanningMap_surjective m k l
  | specialOrthogonal n => exact specialOrthogonalSpanningMap_surjective n k l

/-- Basis-bijectivity criterion for a single factor `tag` on `(k, l)`. -/
def ClassicalFactorTag.IsBasisRange (tag : ClassicalFactorTag) (k l : ℕ) : Prop :=
  match tag with
  | .orthogonal n => l + k ≤ 2 * n
  | .symplectic m => l + k ≤ 2 * m
  | .specialOrthogonal n => (l + k < n ∨ ¬ (Even n ↔ Even (l + k))) ∧ l + k ≤ 2 * n

@[simp]
theorem ClassicalFactorTag.isBasisRange_orthogonal (n k l : ℕ) :
    (ClassicalFactorTag.orthogonal n).IsBasisRange k l ↔ l + k ≤ 2 * n := Iff.rfl

@[simp]
theorem ClassicalFactorTag.isBasisRange_symplectic (m k l : ℕ) :
    (ClassicalFactorTag.symplectic m).IsBasisRange k l ↔ l + k ≤ 2 * m := Iff.rfl

@[simp]
theorem ClassicalFactorTag.isBasisRange_specialOrthogonal (n k l : ℕ) :
    (ClassicalFactorTag.specialOrthogonal n).IsBasisRange k l ↔
      (l + k < n ∨ ¬ (Even n ↔ Even (l + k))) ∧ l + k ≤ 2 * n := Iff.rfl

theorem factorSpanningMap_bijective_of_isBasisRange {tag : ClassicalFactorTag} {k l : ℕ}
    (h : tag.IsBasisRange k l) : Function.Bijective (factorSpanningMap tag k l) := by
  cases tag with
  | orthogonal n => exact orthogonalSpanningMap_bijective h
  | symplectic m => exact symplecticSpanningMap_bijective h
  | specialOrthogonal n => exact specialOrthogonalSpanningMap_bijective h.1 h.2

/-- Product standard basis of `⨂[ℝ] r : Fin p, ⨂[ℝ]^(k r) (factorIndex (tags r) → ℝ)`. -/
noncomputable def localTensorStdBasis {p : ℕ} (tags : Fin p → ClassicalFactorTag) (k : Fin p → ℕ) :
    Module.Basis (∀ r : Fin p, Fin (k r) → factorIndex (tags r)) ℝ
      (⨂[ℝ] r : Fin p, ⨂[ℝ]^(k r) (factorIndex (tags r) → ℝ)) :=
  Basis.piTensorProduct fun r ↦ tensorStdBasis (factorIndex (tags r)) (k r)

/-- Matrix isomorphism for linear maps between external tensor products of classical-group
tensor powers. -/
noncomputable def toLocalTensorMatrix {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (k l : Fin p → ℕ) :
    ((⨂[ℝ] r : Fin p, ⨂[ℝ]^(k r) (factorIndex (tags r) → ℝ)) →ₗ[ℝ]
      (⨂[ℝ] r : Fin p, ⨂[ℝ]^(l r) (factorIndex (tags r) → ℝ))) ≃ₗ[ℝ]
    Matrix (∀ r : Fin p, Fin (l r) → factorIndex (tags r))
      (∀ r : Fin p, Fin (k r) → factorIndex (tags r)) ℝ :=
  LinearMap.toMatrix (localTensorStdBasis tags k) (localTensorStdBasis tags l)

/-- `ι`-fold Kronecker product of a family of matrices `A : ∀ r : ι, Matrix (α r) (β r) ℝ`. -/
def matrixPiKronecker {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (A : ∀ r : ι, Matrix (α r) (β r) ℝ) : Matrix (∀ r : ι, α r) (∀ r : ι, β r) ℝ :=
  Matrix.of fun I J ↦ ∏ r : ι, A r (I r) (J r)

theorem matrixPiKronecker_def {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (A : ∀ r : ι, Matrix (α r) (β r) ℝ) :
    matrixPiKronecker A = Matrix.of fun I J ↦ ∏ r : ι, A r (I r) (J r) := by rfl

@[simp]
theorem matrixPiKronecker_apply {ι : Type*} [Fintype ι] {α β : ι → Type*}
    (A : ∀ r : ι, Matrix (α r) (β r) ℝ) (I : ∀ r : ι, α r) (J : ∀ r : ι, β r) :
    matrixPiKronecker A I J = ∏ r : ι, A r (I r) (J r) := by rfl

theorem matrixPiKronecker_finTwo {α β : Fin 2 → Type*}
    (A : ∀ r : Fin 2, Matrix (α r) (β r) ℝ) (i₀ : α 0) (i₁ : α 1) (j₀ : β 0) (j₁ : β 1) :
    matrixPiKronecker A (Fin.cases i₀ (Fin.cases i₁ finZeroElim))
        (Fin.cases j₀ (Fin.cases j₁ finZeroElim)) =
      Matrix.kroneckerMap (· * ·) (A 0) (A 1) (i₀, i₁) (j₀, j₁) := by
  rw [matrixPiKronecker_apply, Fin.prod_univ_two, Matrix.kroneckerMap_apply]; rfl

theorem toLocalTensorMatrix_piTensorProduct_map {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (k l : Fin p → ℕ)
    (φ : ∀ r : Fin p,
      (⨂[ℝ]^(k r) (factorIndex (tags r) → ℝ)) →ₗ[ℝ]
        (⨂[ℝ]^(l r) (factorIndex (tags r) → ℝ))) :
    toLocalTensorMatrix tags k l (PiTensorProduct.map φ) =
      matrixPiKronecker fun r ↦ toTensorMatrix (factorIndex (tags r)) (k r) (l r) (φ r) := by
  ext I J
  rw [toLocalTensorMatrix, LinearMap.toMatrix_apply, localTensorStdBasis, localTensorStdBasis,
    Basis.piTensorProduct_apply, PiTensorProduct.map_tprod,
    Basis.piTensorProduct_repr_tprod_apply, matrixPiKronecker_apply]
  exact Finset.prod_congr rfl fun r _ ↦ (toTensorMatrix_apply _ _ _ _ _ _).symm

/-- Local-symmetry spanning map `\bigotimes_{r=1}^p Θ_{k_r, n_r}^{l_r}` from
`⨂_r A_{k_r}^{l_r}(n_r)` to `Hom_{∏_r G(n_r)}(⨂_r (ℝ^{n_r})^{⊗ k_r}, ⨂_r (ℝ^{n_r})^{⊗ l_r})`. -/
noncomputable def localSymmetrySpanningMap {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (k l : Fin p → ℕ) :
    (⨂[ℝ] r : Fin p, factorDiagramSpace (tags r) (k r) (l r)) →ₗ[ℝ]
      Representation.IntertwiningMap
        (externalTensorRep fun r ↦ factorTensorRep (tags r) (k r))
        (externalTensorRep fun r ↦ factorTensorRep (tags r) (l r)) :=
  have : ∀ r, Module.Finite ℝ (⨂[ℝ]^(k r) (factorIndex (tags r) → ℝ)) := fun r ↦
    Module.Finite.of_basis (tensorStdBasis (factorIndex (tags r)) (k r))
  (externalTensorIntertwiningEquiv
      (fun r ↦ factorTensorRep (tags r) (k r))
      (fun r ↦ factorTensorRep (tags r) (l r))).toLinearMap ∘ₗ
    PiTensorProduct.map fun r ↦ factorSpanningMap (tags r) (k r) (l r)

private theorem piTensorProduct_map_surjective {ι : Type*} {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℝ (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module ℝ (N i)]
    (f : ∀ i, M i →ₗ[ℝ] N i) (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (PiTensorProduct.map f) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]; intro y _
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c w =>
    choose v hv using fun i ↦ hf i (w i)
    exact Submodule.smul_mem _ c ⟨PiTensorProduct.tprod ℝ v, by simp [hv]⟩
  | add x z hx hz => exact Submodule.add_mem _ (hx trivial) (hz trivial)

/-- **Section 8 local-symmetry surjectivity theorem**:
`localSymmetrySpanningMap tags k l` is surjective for all `p`, `tags`, `k`, and `l`. -/
theorem localSymmetrySpanningMap_surjective {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (k l : Fin p → ℕ) : Function.Surjective (localSymmetrySpanningMap tags k l) := by
  have : ∀ r, Module.Finite ℝ (⨂[ℝ]^(k r) (factorIndex (tags r) → ℝ)) := fun r ↦
    Module.Finite.of_basis (tensorStdBasis (factorIndex (tags r)) (k r))
  exact (externalTensorIntertwiningEquiv _ _).surjective.comp
    (piTensorProduct_map_surjective _ fun r ↦ factorSpanningMap_surjective (tags r) (k r) (l r))

/-- Matrix of the image of a pure basis diagram tensor under `localSymmetrySpanningMap` equals the
`p`-fold Kronecker product of the individual diagram matrices (Section 8). -/
theorem toLocalTensorMatrix_localSymmetrySpanningMap_tprod {p : ℕ}
    (tags : Fin p → ClassicalFactorTag) (k l : Fin p → ℕ)
    (d : ∀ r : Fin p, factorDiagramIndex (tags r) (k r) (l r)) :
    toLocalTensorMatrix tags k l
        (localSymmetrySpanningMap tags k l
          (PiTensorProduct.tprod ℝ fun r ↦ factorDiagramBasis (tags r) (k r) (l r) (d r))
        ).toLinearMap =
      matrixPiKronecker fun r ↦ factorDiagramMatrix (tags r) (k r) (l r) (d r) := by
  have : ∀ r, Module.Finite ℝ (⨂[ℝ]^(k r) (factorIndex (tags r) → ℝ)) := fun r ↦
    Module.Finite.of_basis (tensorStdBasis (factorIndex (tags r)) (k r))
  change toLocalTensorMatrix tags k l
    (externalTensorIntertwiningEquiv _ _
      (PiTensorProduct.map (fun r ↦ factorSpanningMap (tags r) (k r) (l r))
        (PiTensorProduct.tprod ℝ fun r ↦ factorDiagramBasis (tags r) (k r) (l r) (d r)))
    ).toLinearMap = _
  rw [PiTensorProduct.map_tprod]; simp_rw [factorSpanningMap_basis]
  rw [toLinearMap_externalTensorIntertwiningEquiv_tprod, toLocalTensorMatrix_piTensorProduct_map]
  congr 1; ext r : 1; exact toTensorMatrix_factorDiagramHom (tags r) (k r) (l r) (d r)

/-- Basis diagram tensor products span the entire local-symmetry intertwining space. -/
theorem span_localSymmetryDiagramHom_eq {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (k l : Fin p → ℕ) :
    Submodule.span ℝ
        (Set.range fun d : ∀ r : Fin p, factorDiagramIndex (tags r) (k r) (l r) ↦
          localSymmetrySpanningMap tags k l
            (PiTensorProduct.tprod ℝ fun r ↦ factorDiagramBasis (tags r) (k r) (l r) (d r))) =
      ⊤ := by
  rw [eq_top_iff]; intro F _; obtain ⟨z, rfl⟩ := localSymmetrySpanningMap_surjective tags k l F
  let b := Basis.piTensorProduct fun r ↦ factorDiagramBasis (tags r) (k r) (l r)
  rw [← b.sum_repr z, map_sum]; refine Submodule.sum_mem _ fun d _ ↦ ?_
  rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, by simp [b]⟩)

/-- `p`-fold Kronecker products of individual diagram matrices span the matrix space of
`Hom_{∏_r G(n_r)}(⨂_r (ℝ^{n_r})^{⊗ k_r}, ⨂_r (ℝ^{n_r})^{⊗ l_r})`. -/
theorem span_localSymmetryDiagramMatrix_eq {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (k l : Fin p → ℕ) :
    Submodule.span ℝ
        (Set.range fun d : ∀ r : Fin p, factorDiagramIndex (tags r) (k r) (l r) ↦
          matrixPiKronecker fun r ↦ factorDiagramMatrix (tags r) (k r) (l r) (d r)) =
      Submodule.map ((toLocalTensorMatrix tags k l).toLinearMap.comp
        ((Submodule.subtype (homLinearSubmodule
          (externalTensorRep fun r ↦ factorTensorRep (tags r) (k r))
          (externalTensorRep fun r ↦ factorTensorRep (tags r) (l r)))).comp
          (intertwiningMapLinearEquivHomSubmodule
            (externalTensorRep fun r ↦ factorTensorRep (tags r) (k r))
            (externalTensorRep fun r ↦ factorTensorRep (tags r) (l r))).toLinearMap)) ⊤ := by
  let L := (toLocalTensorMatrix tags k l).toLinearMap.comp
    ((Submodule.subtype (homLinearSubmodule
      (externalTensorRep fun r ↦ factorTensorRep (tags r) (k r))
      (externalTensorRep fun r ↦ factorTensorRep (tags r) (l r)))).comp
      (intertwiningMapLinearEquivHomSubmodule
        (externalTensorRep fun r ↦ factorTensorRep (tags r) (k r))
        (externalTensorRep fun r ↦ factorTensorRep (tags r) (l r))).toLinearMap)
  have hrange :
      (Set.range fun d : ∀ r : Fin p, factorDiagramIndex (tags r) (k r) (l r) ↦
          matrixPiKronecker fun r ↦ factorDiagramMatrix (tags r) (k r) (l r) (d r)) =
        L '' (Set.range fun d : ∀ r : Fin p, factorDiagramIndex (tags r) (k r) (l r) ↦
          localSymmetrySpanningMap tags k l
            (PiTensorProduct.tprod ℝ fun r ↦ factorDiagramBasis (tags r) (k r) (l r) (d r))) := by
    ext M; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor <;> rintro ⟨d, rfl⟩ <;>
      exact ⟨d, by simp [L, toLocalTensorMatrix_localSymmetrySpanningMap_tprod]⟩
  rw [hrange, ← Submodule.map_span, span_localSymmetryDiagramHom_eq]

/-- When every factor spanning map `factorSpanningMap (tags r) (k r) (l r)` is bijective,
`localSymmetrySpanningMap tags k l` is bijective. -/
theorem localSymmetrySpanningMap_bijective_of_factors {p : ℕ}
    (tags : Fin p → ClassicalFactorTag) (k l : Fin p → ℕ)
    (hf : ∀ r, Function.Bijective (factorSpanningMap (tags r) (k r) (l r))) :
    Function.Bijective (localSymmetrySpanningMap tags k l) := by
  have : ∀ r, Module.Finite ℝ (⨂[ℝ]^(k r) (factorIndex (tags r) → ℝ)) := fun r ↦
    Module.Finite.of_basis (tensorStdBasis (factorIndex (tags r)) (k r))
  let eqFactors := PiTensorProduct.congr fun r ↦
    LinearEquiv.ofBijective (factorSpanningMap (tags r) (k r) (l r)) (hf r)
  have hcomp : localSymmetrySpanningMap tags k l =
      (externalTensorIntertwiningEquiv
        (fun r ↦ factorTensorRep (tags r) (k r))
        (fun r ↦ factorTensorRep (tags r) (l r))).toLinearMap ∘ₗ eqFactors.toLinearMap := by
    apply PiTensorProduct.ext; ext x; simp [localSymmetrySpanningMap, eqFactors]
  rw [hcomp]; exact (externalTensorIntertwiningEquiv _ _).bijective.comp eqFactors.bijective

/-- When every factor satisfies its basis/promotion range, `localSymmetrySpanningMap` is
bijective. -/
theorem localSymmetrySpanningMap_bijective {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (k l : Fin p → ℕ) (h : ∀ r, (tags r).IsBasisRange (k r) (l r)) :
    Function.Bijective (localSymmetrySpanningMap tags k l) :=
  localSymmetrySpanningMap_bijective_of_factors tags k l fun r ↦
    factorSpanningMap_bijective_of_isBasisRange (h r)

/-! ### Feature and Bias Extensions for Local Symmetries -/

/-- Feature-augmented local-symmetry intertwining maps are spanned by tensoring pure local diagram
tensors with feature matrix units (Section 8). -/
theorem span_localSymmetryFeatureDiagramHom_eq {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (k l : Fin p → ℕ) (d_in d_out : ℕ) :
    Submodule.span ℝ
        (Set.range fun q : (∀ r : Fin p, factorDiagramIndex (tags r) (k r) (l r)) ×
            Fin d_out × Fin d_in ↦
          (localSymmetrySpanningMap tags k l
              (PiTensorProduct.tprod ℝ fun r ↦
                factorDiagramBasis (tags r) (k r) (l r) (q.1 r))).tensor
            (featureUnitHom d_in d_out q.2.1 q.2.2)) =
      ⊤ := by
  rw [eq_top_iff]; intro F _
  let R₁ := externalTensorRep fun r ↦ factorTensorRep (tags r) (k r)
  let R₂ := externalTensorRep fun r ↦ factorTensorRep (tags r) (l r)
  let E := intertwiningMapTprodTrivialEquiv R₁ R₂ d_in d_out
  have hFsum : F = ∑ i : Fin d_out, ∑ j : Fin d_in,
      (E F i j).tensor (featureUnitHom d_in d_out i j) :=
    (E.symm_apply_apply F).symm.trans (intertwiningMapTprodTrivialEquiv_symm_apply _ _ _ _ (E F))
  rw [hFsum]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
  have hmem : E F i j ∈
      Submodule.span ℝ
        (Set.range fun d : ∀ r : Fin p, factorDiagramIndex (tags r) (k r) (l r) ↦
          localSymmetrySpanningMap tags k l
            (PiTensorProduct.tprod ℝ fun r ↦ factorDiagramBasis (tags r) (k r) (l r) (d r))) := by
    rw [span_localSymmetryDiagramHom_eq]; trivial
  let R : Representation.IntertwiningMap R₁ R₂ →ₗ[ℝ]
      Representation.IntertwiningMap
        (R₁.tprod (Representation.trivial ℝ (∀ r, factorGroup (tags r)) (Fin d_in → ℝ)))
        (R₂.tprod (Representation.trivial ℝ (∀ r, factorGroup (tags r)) (Fin d_out → ℝ))) :=
    { toFun := fun f ↦ f.tensor (featureUnitHom d_in d_out i j)
      map_add' := fun _ _ ↦ by
        apply Representation.IntertwiningMap.ext; apply TensorProduct.ext'; intro _ _; simp
      map_smul' := fun _ _ ↦ by
        apply Representation.IntertwiningMap.ext; apply TensorProduct.ext'; intro _ _; simp }
  have hfeat := Submodule.apply_mem_span_image_of_mem_span R hmem
  rw [← Set.range_comp] at hfeat
  exact Submodule.span_mono (by rintro _ ⟨d, rfl⟩; exact ⟨(d, i, j), rfl⟩) hfeat

/-- Invariant bias vectors for a direct-product local-symmetry representation `∏_r G(n_r)` are
spanned by evaluating `localSymmetrySpanningMap tags (fun _ ↦ 0) l` on pure diagram tensors at the
empty input tensor (Section 8). -/
theorem span_localSymmetryBiasVector_eq {p : ℕ} (tags : Fin p → ClassicalFactorTag)
    (l : Fin p → ℕ) :
    Submodule.span ℝ
        (Set.range fun d : ∀ r : Fin p, factorDiagramIndex (tags r) 0 (l r) ↦
          localSymmetrySpanningMap tags (fun _ ↦ 0) l
            (PiTensorProduct.tprod ℝ fun r ↦ factorDiagramBasis (tags r) 0 (l r) (d r))
            (PiTensorProduct.tprod ℝ fun _ ↦ PiTensorProduct.tprod ℝ isEmptyElim)) =
      (externalTensorRep fun r ↦ factorTensorRep (tags r) (l r)).invariants := by
  let v₀ : ⨂[ℝ] r : Fin p, ⨂[ℝ]^0 (factorIndex (tags r) → ℝ) :=
    PiTensorProduct.tprod ℝ fun _ ↦ PiTensorProduct.tprod ℝ isEmptyElim
  have hrep0_tag : ∀ (t : ClassicalFactorTag) (gr : factorGroup t),
      factorTensorRep t 0 gr = LinearMap.id := fun t gr ↦ by
    cases t with
    | orthogonal n =>
      dsimp [factorTensorRep]
      rw [orthogonalTensorRep_apply,
        show (fun _ : Fin 0 ↦ (gr : Matrix (Fin n) (Fin n) ℝ).mulVecLin) =
          fun _ ↦ LinearMap.id from funext fun q ↦ Fin.elim0 q,
        PiTensorProduct.map_id]
    | symplectic m =>
      dsimp [factorTensorRep]
      rw [symplecticTensorRep_apply,
        show (fun _ : Fin 0 ↦
            (gr : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ).mulVecLin) =
          fun _ ↦ LinearMap.id from funext fun q ↦ Fin.elim0 q,
        PiTensorProduct.map_id]
    | specialOrthogonal n =>
      dsimp [factorTensorRep]
      rw [specialOrthogonalTensorRep_apply,
        show (fun _ : Fin 0 ↦ (gr : Matrix (Fin n) (Fin n) ℝ).mulVecLin) =
          fun _ ↦ LinearMap.id from funext fun q ↦ Fin.elim0 q,
        PiTensorProduct.map_id]
  have hact0 : ∀ g : ∀ r, factorGroup (tags r),
      externalTensorRep (fun r ↦ factorTensorRep (tags r) 0) g = LinearMap.id := fun g ↦ by
    rw [externalTensorRep_apply,
      show (fun r ↦ factorTensorRep (tags r) 0 (g r)) = fun _ ↦ LinearMap.id from
        funext fun r ↦ hrep0_tag (tags r) (g r),
      PiTensorProduct.map_id]
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨d, rfl⟩
    rw [SetLike.mem_coe, Representation.mem_invariants]; intro g
    let F := localSymmetrySpanningMap tags (fun _ ↦ 0) l
      (PiTensorProduct.tprod ℝ fun r ↦ factorDiagramBasis (tags r) 0 (l r) (d r))
    have hg := Representation.IntertwiningMap.isIntertwining _ _ F g v₀
    rw [hact0 g, LinearMap.id_apply] at hg; exact hg.symm
  · intro c hc
    rw [Representation.mem_invariants] at hc
    let e0 : ∀ r : Fin p, ⨂[ℝ]^0 (factorIndex (tags r) → ℝ) →ₗ[ℝ] ℝ :=
      fun _ ↦ (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap
    let φ : (⨂[ℝ] r : Fin p, ⨂[ℝ]^0 (factorIndex (tags r) → ℝ)) →ₗ[ℝ] ℝ :=
      PiTensorProduct.lift ((MultilinearMap.mkPiRing ℝ (Fin p) (1 : ℝ)).compLinearMap e0)
    have hφ : φ v₀ = 1 := by
      simp [φ, v₀, e0]
    let Fc : Representation.IntertwiningMap
        (externalTensorRep fun r ↦ factorTensorRep (tags r) 0)
        (externalTensorRep fun r ↦ factorTensorRep (tags r) (l r)) :=
      LinearMap.intertwiningMap_of_isIntertwiningMap _ _
        ((LinearMap.toSpanSingleton ℝ _ c).comp φ) fun g x ↦ by
          rw [hact0 g, LinearMap.id_apply, LinearMap.comp_apply,
            LinearMap.toSpanSingleton_apply, map_smul, hc g]
    have hFc_v0 : Fc v₀ = c := by
      change (LinearMap.toSpanSingleton ℝ _ c (φ v₀)) = c
      rw [hφ, LinearMap.toSpanSingleton_apply, one_smul]
    have hmem : Fc ∈ Submodule.span ℝ
        (Set.range fun d : ∀ r : Fin p, factorDiagramIndex (tags r) 0 (l r) ↦
          localSymmetrySpanningMap tags (fun _ ↦ 0) l
            (PiTensorProduct.tprod ℝ fun r ↦ factorDiagramBasis (tags r) 0 (l r) (d r))) := by
      rw [span_localSymmetryDiagramHom_eq]; trivial
    rw [← hFc_v0]
    refine Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ ha hb ↦ by
        change (x₁ + x₂) v₀ ∈ _; rw [Representation.IntertwiningMap.coe_add, Pi.add_apply]
        exact Submodule.add_mem _ ha hb)
      (fun a _ _ ha ↦ by
        rw [Representation.IntertwiningMap.smul_apply]; exact Submodule.smul_mem _ a ha) hmem
    rintro _ ⟨d, rfl⟩; exact Submodule.subset_span ⟨d, rfl⟩

end Papers.arxiv_2212_08630
