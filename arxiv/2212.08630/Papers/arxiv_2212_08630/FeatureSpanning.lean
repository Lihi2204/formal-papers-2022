module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Brauer's Group
   Equivariant Neural Networks", arXiv:2212.08630 (v1), https://arxiv.org/abs/2212.08630.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08630.Features
public import Papers.arxiv_2212_08630.SpanningOrthogonal
public import Papers.arxiv_2212_08630.SpanningSymplectic
public import Papers.arxiv_2212_08630.SpanningSpecialOrthogonal

/-!
# Feature-Augmented Diagram Spanning Sets for $O(n)$, $Sp(2m)$, and $SO(n)$

This module formalizes the classical-group feature-augmented diagram matrices and spanning/basis
theorems of Section 7.1 (Eq. (38)) of Edward Pearce-Crump, *"Brauer's Group Equivariant Neural
Networks"* (`arXiv:2212.08630v1`), specializing the hom-feature factorization from
`Papers.arxiv_2212_08630.Features` to $O(n)$, $Sp(2m)$, and $SO(n)$.

## Main declarations

* `Papers.arxiv_2212_08630.orthogonalFeatureDiagramMatrix`,
  `Papers.arxiv_2212_08630.symplecticFeatureDiagramMatrix`,
  `Papers.arxiv_2212_08630.groodFeatureDiagramMatrix`: feature-augmented diagram matrices
  $E_{\beta, i, j}$, $F_{\beta, i, j}$, and $H_{\alpha, i, j}$ (`⊗ₖ E_{i,j}`) together with their
  `featureMatrixUnit` expansions.
* `Papers.arxiv_2212_08630.orthogonalFeatureDiagramHom`,
  `Papers.arxiv_2212_08630.span_orthogonalFeatureDiagramHom_eq`,
  `Papers.arxiv_2212_08630.span_orthogonalFeatureDiagramMatrix_eq`,
  `Papers.arxiv_2212_08630.orthogonalFeatureDiagramBasisHom`: spanning sets, matrix
  characterizations, and Lehrer–Zhang bases for $O(n)$ with features.
* `Papers.arxiv_2212_08630.symplecticFeatureDiagramHom`,
  `Papers.arxiv_2212_08630.span_symplecticFeatureDiagramHom_eq`,
  `Papers.arxiv_2212_08630.span_symplecticFeatureDiagramMatrix_eq`,
  `Papers.arxiv_2212_08630.symplecticFeatureDiagramBasisHom`: spanning sets, matrix
  characterizations, and Lehrer–Zhang bases for $Sp(2m)$ with features.
* `Papers.arxiv_2212_08630.specialOrthogonalFeatureBrauerHom`,
  `Papers.arxiv_2212_08630.groodFeatureDiagramHom`,
  `Papers.arxiv_2212_08630.span_specialOrthogonalFeatureDiagramHom_eq`,
  `Papers.arxiv_2212_08630.span_specialOrthogonalFeatureDiagramMatrix_eq`: spanning sets and
  matrix characterizations for $SO(n)$ with features.

## Source correspondence

* Section 7.1 (Eq. (38)) of `arXiv:2212.08630v1`:
  `orthogonalFeatureDiagramMatrix`, `symplecticFeatureDiagramMatrix`, `groodFeatureDiagramMatrix`,
  `span_orthogonalFeatureDiagramHom_eq`, `span_symplecticFeatureDiagramHom_eq`,
  `span_specialOrthogonalFeatureDiagramHom_eq`.
-/

public section

namespace Papers.arxiv_2212_08630

open Matrix Module
open scoped TensorProduct

/-! ### Feature-Augmented Diagram Matrices -/

/-- Feature-augmented orthogonal diagram matrix `E_{β, i, j}` (`E_β ⊗ₖ E_{i,j}`). -/
def orthogonalFeatureDiagramMatrix (n k l d_k d_l : ℕ) (β : BrauerDiagramKL k l)
    (i : Fin d_l) (j : Fin d_k) :
    Matrix ((Fin l → Fin n) × Fin d_l) ((Fin k → Fin n) × Fin d_k) ℝ :=
  Matrix.kroneckerMap (· * ·) (orthogonalDiagramMatrix n k l β) (matrixUnit i j)

theorem orthogonalFeatureDiagramMatrix_def (n k l d_k d_l : ℕ) (β : BrauerDiagramKL k l)
    (i : Fin d_l) (j : Fin d_k) :
    orthogonalFeatureDiagramMatrix n k l d_k d_l β i j =
      Matrix.kroneckerMap (· * ·) (orthogonalDiagramMatrix n k l β) (matrixUnit i j) := by rfl

@[simp]
theorem orthogonalFeatureDiagramMatrix_apply (n k l d_k d_l : ℕ) (β : BrauerDiagramKL k l)
    (i i' : Fin d_l) (j j' : Fin d_k) (I : Fin l → Fin n) (J : Fin k → Fin n) :
    orthogonalFeatureDiagramMatrix n k l d_k d_l β i j (I, i') (J, j') =
      if i = i' ∧ j = j' then orthogonalDiagramMatrix n k l β I J else 0 := by
  rw [orthogonalFeatureDiagramMatrix_def, Matrix.kroneckerMap_apply, matrixUnit_apply]
  split_ifs <;> simp

theorem orthogonalFeatureDiagramMatrix_eq_sum_featureMatrixUnit_of_blocks (n k l d_k d_l : ℕ)
    (β : BrauerDiagramKL k l) (i : Fin d_l) (j : Fin d_k)
    (r u : Fin ((l + k) / 2) → Fin l ⊕ Fin k)
    (hpair : ∀ p : Fin ((l + k) / 2), β.val (r p) = u p)
    (hcover : ∀ v : Fin l ⊕ Fin k, ∃ p : Fin ((l + k) / 2), v = r p ∨ v = u p) :
    orthogonalFeatureDiagramMatrix n k l d_k d_l β i j =
      ∑ I : Fin l → Fin n, ∑ J : Fin k → Fin n,
        (∏ p : Fin ((l + k) / 2),
          if Sum.elim I J (r p) = Sum.elim I J (u p) then (1 : ℝ) else 0) •
          featureMatrixUnit I i J j := by
  rw [orthogonalFeatureDiagramMatrix_def,
    orthogonalDiagramMatrix_eq_sum_matrixUnit_of_blocks n k l β r u hpair hcover]
  simp_rw [featureMatrixUnit_def]
  exact kronecker_sum_matrixUnit _ i j

/-- Feature-augmented symplectic diagram matrix `F_{β, i, j}` (`F_β ⊗ₖ E_{i,j}`). -/
def symplecticFeatureDiagramMatrix (m k l d_k d_l : ℕ) (β : BrauerDiagramKL k l)
    (i : Fin d_l) (j : Fin d_k) :
    Matrix ((Fin l → Fin m ⊕ Fin m) × Fin d_l) ((Fin k → Fin m ⊕ Fin m) × Fin d_k) ℝ :=
  Matrix.kroneckerMap (· * ·) (symplecticDiagramMatrix m k l β) (matrixUnit i j)

theorem symplecticFeatureDiagramMatrix_def (m k l d_k d_l : ℕ) (β : BrauerDiagramKL k l)
    (i : Fin d_l) (j : Fin d_k) :
    symplecticFeatureDiagramMatrix m k l d_k d_l β i j =
      Matrix.kroneckerMap (· * ·) (symplecticDiagramMatrix m k l β) (matrixUnit i j) := by rfl

@[simp]
theorem symplecticFeatureDiagramMatrix_apply (m k l d_k d_l : ℕ) (β : BrauerDiagramKL k l)
    (i i' : Fin d_l) (j j' : Fin d_k)
    (I : Fin l → Fin m ⊕ Fin m) (J : Fin k → Fin m ⊕ Fin m) :
    symplecticFeatureDiagramMatrix m k l d_k d_l β i j (I, i') (J, j') =
      if i = i' ∧ j = j' then symplecticDiagramMatrix m k l β I J else 0 := by
  rw [symplecticFeatureDiagramMatrix_def, Matrix.kroneckerMap_apply, matrixUnit_apply]
  split_ifs <;> simp

theorem symplecticFeatureDiagramMatrix_eq_sum_featureMatrixUnit (m k l d_k d_l : ℕ)
    (β : BrauerDiagramKL k l) (i : Fin d_l) (j : Fin d_k) :
    symplecticFeatureDiagramMatrix m k l d_k d_l β i j =
      ∑ I : Fin l → Fin m ⊕ Fin m, ∑ J : Fin k → Fin m ⊕ Fin m,
        (∏ a ∈ brauerUpperVertices β,
          symplecticEdgeFactor m a (β.val a) (Sum.elim I J a) (Sum.elim I J (β.val a))) •
          featureMatrixUnit I i J j := by
  rw [symplecticFeatureDiagramMatrix_def, symplecticDiagramMatrix_eq_sum_matrixUnit]
  simp_rw [featureMatrixUnit_def]
  exact kronecker_sum_matrixUnit _ i j

/-- Feature-augmented Brauer–Grood diagram matrix `H_{α, i, j}` (`H_α ⊗ₖ E_{i,j}`). -/
noncomputable def groodFeatureDiagramMatrix (n k l d_k d_l : ℕ)
    (α : BrauerGroodDiagram k l n) (i : Fin d_l) (j : Fin d_k) :
    Matrix ((Fin l → Fin n) × Fin d_l) ((Fin k → Fin n) × Fin d_k) ℝ :=
  Matrix.kroneckerMap (· * ·) (groodDiagramMatrix n k l α) (matrixUnit i j)

theorem groodFeatureDiagramMatrix_def (n k l d_k d_l : ℕ) (α : BrauerGroodDiagram k l n)
    (i : Fin d_l) (j : Fin d_k) :
    groodFeatureDiagramMatrix n k l d_k d_l α i j =
      Matrix.kroneckerMap (· * ·) (groodDiagramMatrix n k l α) (matrixUnit i j) := by rfl

@[simp]
theorem groodFeatureDiagramMatrix_apply (n k l d_k d_l : ℕ) (α : BrauerGroodDiagram k l n)
    (i i' : Fin d_l) (j j' : Fin d_k) (I : Fin l → Fin n) (J : Fin k → Fin n) :
    groodFeatureDiagramMatrix n k l d_k d_l α i j (I, i') (J, j') =
      if i = i' ∧ j = j' then groodDiagramMatrix n k l α I J else 0 := by
  rw [groodFeatureDiagramMatrix_def, Matrix.kroneckerMap_apply, matrixUnit_apply]
  split_ifs <;> simp

theorem groodFeatureDiagramMatrix_eq_sum_featureMatrixUnit (n k l d_k d_l : ℕ)
    (α : BrauerGroodDiagram k l n) (i : Fin d_l) (j : Fin d_k) :
    groodFeatureDiagramMatrix n k l d_k d_l α i j =
      ∑ I : Fin l → Fin n, ∑ J : Fin k → Fin n,
        (groodSignFactor (groodFreeTuple α I J) * ∏ u ∈ groodUpperVertices α,
          if Sum.elim I J u.1 = Sum.elim I J (α.matching.val u).1 then (1 : ℝ) else 0) •
          featureMatrixUnit I i J j := by
  rw [groodFeatureDiagramMatrix_def, groodDiagramMatrix_eq_sum_matrixUnit]
  simp_rw [featureMatrixUnit_def]
  exact kronecker_sum_matrixUnit _ i j

/-! ### Classical-Group Feature Spanning and Basis Theorems -/

/-- Feature-augmented orthogonal diagram homomorphism `E_{β, i, j}`. -/
noncomputable def orthogonalFeatureDiagramHom (n k l d_k d_l : ℕ) (β : BrauerDiagramKL k l)
    (i : Fin d_l) (j : Fin d_k) :
    Representation.IntertwiningMap
      (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) k d_k)
      (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) l d_l) :=
  featureTensorHom (TauCeti.stdOrthogonalRep ℝ n) k l d_k d_l i j
    (intertwiningMapCongr (orthogonalTensorRep_def n k) (orthogonalTensorRep_def n l)
      (orthogonalDiagramHom n k l β))

theorem toFeatureTensorMatrix_orthogonalFeatureDiagramHom (n k l d_k d_l : ℕ)
    (β : BrauerDiagramKL k l) (i : Fin d_l) (j : Fin d_k) :
    toFeatureTensorMatrix (Fin n) k l d_k d_l
        (orthogonalFeatureDiagramHom n k l d_k d_l β i j).toLinearMap =
      orthogonalFeatureDiagramMatrix n k l d_k d_l β i j := by
  rw [orthogonalFeatureDiagramHom, toLinearMap_featureTensorHom,
    toFeatureTensorMatrix_tensorProduct_map, toLinearMap_intertwiningMapCongr,
    toTensorMatrix_orthogonalDiagramHom, toMatrix_featureUnitHom,
    orthogonalFeatureDiagramMatrix_def]

/-- **Section 7.1 spanning theorem for $O(n)$ (Eq. (38))**:
`{ E_{β, i, j} | β : BrauerDiagramKL k l, i : Fin d_l, j : Fin d_k }` spans
`Hom_{O(n)}((ℝ^n)^{⊗ k} ⊗ ℝ^{d_k}, (ℝ^n)^{⊗ l} ⊗ ℝ^{d_l})`. -/
theorem span_orthogonalFeatureDiagramHom_eq (n k l d_k d_l : ℕ) :
    Submodule.span ℝ (Set.range fun p : BrauerDiagramKL k l × Fin d_l × Fin d_k ↦
      orthogonalFeatureDiagramHom n k l d_k d_l p.1 p.2.1 p.2.2) = ⊤ :=
  span_featureDiagramHom_eq_of_span (orthogonalTensorRep_def n k) (orthogonalTensorRep_def n l)
    (orthogonalDiagramHom n k l) (span_orthogonalDiagramHom_eq_top n k l)

theorem span_orthogonalFeatureDiagramMatrix_eq (n k l d_k d_l : ℕ) :
    Submodule.span ℝ (Set.range fun p : BrauerDiagramKL k l × Fin d_l × Fin d_k ↦
      orthogonalFeatureDiagramMatrix n k l d_k d_l p.1 p.2.1 p.2.2) =
      Submodule.map ((toFeatureTensorMatrix (Fin n) k l d_k d_l).toLinearMap.comp
        ((Submodule.subtype (homLinearSubmodule
          (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) k d_k)
          (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) l d_l))).comp
          (intertwiningMapLinearEquivHomSubmodule
            (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) k d_k)
            (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) l d_l)).toLinearMap)) ⊤ :=
  span_featureDiagramMatrix_eq_of_span _ _ (span_orthogonalFeatureDiagramHom_eq n k l d_k d_l)
    fun p ↦ toFeatureTensorMatrix_orthogonalFeatureDiagramHom n k l d_k d_l p.1 p.2.1 p.2.2

theorem linearIndependent_orthogonalFeatureDiagramHom {n k l d_k d_l : ℕ}
    (hle : l + k ≤ 2 * n) :
    LinearIndependent ℝ (fun p : BrauerDiagramKL k l × Fin d_l × Fin d_k ↦
      orthogonalFeatureDiagramHom n k l d_k d_l p.1 p.2.1 p.2.2) :=
  linearIndependent_featureDiagramHom_of_linearIndependent
    (orthogonalTensorRep_def n k) (orthogonalTensorRep_def n l)
    (linearIndependent_orthogonalDiagramHom hle)

/-- Basis `{ E_{β, i, j} }` of `Hom_{O(n)}((ℝ^n)^{⊗ k} ⊗ ℝ^{d_k}, (ℝ^n)^{⊗ l} ⊗ ℝ^{d_l})`
when `l + k ≤ 2 * n`. -/
noncomputable def orthogonalFeatureDiagramBasisHom {n k l : ℕ} (d_k d_l : ℕ)
    (hle : l + k ≤ 2 * n) :
    Module.Basis (BrauerDiagramKL k l × Fin d_l × Fin d_k) ℝ
      (Representation.IntertwiningMap
        (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) k d_k)
        (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) l d_l)) :=
  Module.Basis.mk (linearIndependent_orthogonalFeatureDiagramHom hle)
    (by rw [span_orthogonalFeatureDiagramHom_eq])

@[simp]
theorem orthogonalFeatureDiagramBasisHom_apply {n k l : ℕ} (d_k d_l : ℕ)
    (hle : l + k ≤ 2 * n) (p : BrauerDiagramKL k l × Fin d_l × Fin d_k) :
    orthogonalFeatureDiagramBasisHom d_k d_l hle p =
      orthogonalFeatureDiagramHom n k l d_k d_l p.1 p.2.1 p.2.2 := by
  simp [orthogonalFeatureDiagramBasisHom]

theorem finrank_intertwiningMap_orthogonalFeature_of_even {n k l : ℕ} (d_k d_l : ℕ)
    (hle : l + k ≤ 2 * n) (heven : Even (l + k)) :
    Module.finrank ℝ (Representation.IntertwiningMap
      (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) k d_k)
      (featureTensorRep (TauCeti.stdOrthogonalRep ℝ n) l d_l)) =
      (l + k - 1).doubleFactorial * (d_l * d_k) := by
  rw [Module.finrank_eq_card_basis (orthogonalFeatureDiagramBasisHom d_k d_l hle),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_brauerDiagramKL_of_even heven]

/-- Feature-augmented symplectic diagram homomorphism `F_{β, i, j}`. -/
noncomputable def symplecticFeatureDiagramHom (m k l d_k d_l : ℕ) (β : BrauerDiagramKL k l)
    (i : Fin d_l) (j : Fin d_k) :
    Representation.IntertwiningMap
      (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) k d_k)
      (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) l d_l) :=
  featureTensorHom (TauCeti.stdSymplecticRep ℝ m) k l d_k d_l i j
    (intertwiningMapCongr (symplecticTensorRep_def m k) (symplecticTensorRep_def m l)
      (symplecticDiagramHom m k l β))

theorem toFeatureTensorMatrix_symplecticFeatureDiagramHom (m k l d_k d_l : ℕ)
    (β : BrauerDiagramKL k l) (i : Fin d_l) (j : Fin d_k) :
    toFeatureTensorMatrix (Fin m ⊕ Fin m) k l d_k d_l
        (symplecticFeatureDiagramHom m k l d_k d_l β i j).toLinearMap =
      symplecticFeatureDiagramMatrix m k l d_k d_l β i j := by
  rw [symplecticFeatureDiagramHom, toLinearMap_featureTensorHom,
    toFeatureTensorMatrix_tensorProduct_map, toLinearMap_intertwiningMapCongr,
    toTensorMatrix_symplecticDiagramHom, toMatrix_featureUnitHom,
    symplecticFeatureDiagramMatrix_def]

/-- **Section 7.1 spanning theorem for $Sp(2m)$ (Eq. (38))**:
`{ F_{β, i, j} | β : BrauerDiagramKL k l, i : Fin d_l, j : Fin d_k }` spans
`Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k} ⊗ ℝ^{d_k}, (ℝ^{2m})^{⊗ l} ⊗ ℝ^{d_l})`. -/
theorem span_symplecticFeatureDiagramHom_eq (m k l d_k d_l : ℕ) :
    Submodule.span ℝ (Set.range fun p : BrauerDiagramKL k l × Fin d_l × Fin d_k ↦
      symplecticFeatureDiagramHom m k l d_k d_l p.1 p.2.1 p.2.2) = ⊤ :=
  span_featureDiagramHom_eq_of_span (symplecticTensorRep_def m k) (symplecticTensorRep_def m l)
    (symplecticDiagramHom m k l) (span_range_symplecticDiagramHom m k l)

theorem span_symplecticFeatureDiagramMatrix_eq (m k l d_k d_l : ℕ) :
    Submodule.span ℝ (Set.range fun p : BrauerDiagramKL k l × Fin d_l × Fin d_k ↦
      symplecticFeatureDiagramMatrix m k l d_k d_l p.1 p.2.1 p.2.2) =
      Submodule.map ((toFeatureTensorMatrix (Fin m ⊕ Fin m) k l d_k d_l).toLinearMap.comp
        ((Submodule.subtype (homLinearSubmodule
          (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) k d_k)
          (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) l d_l))).comp
          (intertwiningMapLinearEquivHomSubmodule
            (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) k d_k)
            (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) l d_l)).toLinearMap)) ⊤ :=
  span_featureDiagramMatrix_eq_of_span _ _ (span_symplecticFeatureDiagramHom_eq m k l d_k d_l)
    fun p ↦ toFeatureTensorMatrix_symplecticFeatureDiagramHom m k l d_k d_l p.1 p.2.1 p.2.2

theorem linearIndependent_symplecticFeatureDiagramHom {m k l d_k d_l : ℕ}
    (hle : l + k ≤ 2 * m) :
    LinearIndependent ℝ (fun p : BrauerDiagramKL k l × Fin d_l × Fin d_k ↦
      symplecticFeatureDiagramHom m k l d_k d_l p.1 p.2.1 p.2.2) :=
  linearIndependent_featureDiagramHom_of_linearIndependent
    (symplecticTensorRep_def m k) (symplecticTensorRep_def m l)
    (by
      rw [show symplecticDiagramHom m k l = ⇑(symplecticDiagramBasisHom hle) from
        funext fun β ↦ (symplecticDiagramBasisHom_apply hle β).symm]
      exact (symplecticDiagramBasisHom hle).linearIndependent)

/-- Basis `{ F_{β, i, j} }` of `Hom_{Sp(2m)}((ℝ^{2m})^{⊗ k} ⊗ ℝ^{d_k}, (ℝ^{2m})^{⊗ l} ⊗ ℝ^{d_l})`
when `l + k ≤ 2 * m`. -/
noncomputable def symplecticFeatureDiagramBasisHom {m k l : ℕ} (d_k d_l : ℕ)
    (hle : l + k ≤ 2 * m) :
    Module.Basis (BrauerDiagramKL k l × Fin d_l × Fin d_k) ℝ
      (Representation.IntertwiningMap
        (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) k d_k)
        (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) l d_l)) :=
  Module.Basis.mk (linearIndependent_symplecticFeatureDiagramHom hle)
    (by rw [span_symplecticFeatureDiagramHom_eq])

@[simp]
theorem symplecticFeatureDiagramBasisHom_apply {m k l : ℕ} (d_k d_l : ℕ)
    (hle : l + k ≤ 2 * m) (p : BrauerDiagramKL k l × Fin d_l × Fin d_k) :
    symplecticFeatureDiagramBasisHom d_k d_l hle p =
      symplecticFeatureDiagramHom m k l d_k d_l p.1 p.2.1 p.2.2 := by
  simp [symplecticFeatureDiagramBasisHom]

theorem finrank_intertwiningMap_symplecticFeature_of_even {m k l : ℕ} (d_k d_l : ℕ)
    (hle : l + k ≤ 2 * m) (heven : Even (l + k)) :
    Module.finrank ℝ (Representation.IntertwiningMap
      (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) k d_k)
      (featureTensorRep (TauCeti.stdSymplecticRep ℝ m) l d_l)) =
      (l + k - 1).doubleFactorial * (d_l * d_k) := by
  rw [Module.finrank_eq_card_basis (symplecticFeatureDiagramBasisHom d_k d_l hle),
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    card_brauerDiagramKL_of_even heven]

/-- Feature-augmented `SO(n)`-intertwining map corresponding to `E_{β, i, j}`. -/
noncomputable def specialOrthogonalFeatureBrauerHom (n k l d_k d_l : ℕ)
    (β : BrauerDiagramKL k l) (i : Fin d_l) (j : Fin d_k) :
    Representation.IntertwiningMap
      (featureTensorRep (stdSpecialOrthogonalRep n) k d_k)
      (featureTensorRep (stdSpecialOrthogonalRep n) l d_l) :=
  featureTensorHom (stdSpecialOrthogonalRep n) k l d_k d_l i j
    (intertwiningMapCongr (specialOrthogonalTensorRep_def n k)
      (specialOrthogonalTensorRep_def n l) (specialOrthogonalBrauerHom n k l β))

/-- Feature-augmented Brauer–Grood diagram homomorphism `H_{α, i, j}`. -/
noncomputable def groodFeatureDiagramHom (n k l d_k d_l : ℕ) (α : BrauerGroodDiagram k l n)
    (i : Fin d_l) (j : Fin d_k) :
    Representation.IntertwiningMap
      (featureTensorRep (stdSpecialOrthogonalRep n) k d_k)
      (featureTensorRep (stdSpecialOrthogonalRep n) l d_l) :=
  featureTensorHom (stdSpecialOrthogonalRep n) k l d_k d_l i j
    (intertwiningMapCongr (specialOrthogonalTensorRep_def n k)
      (specialOrthogonalTensorRep_def n l) (groodDiagramHom n k l α))

theorem toFeatureTensorMatrix_specialOrthogonalFeatureBrauerHom (n k l d_k d_l : ℕ)
    (β : BrauerDiagramKL k l) (i : Fin d_l) (j : Fin d_k) :
    toFeatureTensorMatrix (Fin n) k l d_k d_l
        (specialOrthogonalFeatureBrauerHom n k l d_k d_l β i j).toLinearMap =
      orthogonalFeatureDiagramMatrix n k l d_k d_l β i j := by
  rw [specialOrthogonalFeatureBrauerHom, toLinearMap_featureTensorHom,
    toFeatureTensorMatrix_tensorProduct_map, toLinearMap_intertwiningMapCongr,
    toTensorMatrix_specialOrthogonalBrauerHom, toMatrix_featureUnitHom,
    orthogonalFeatureDiagramMatrix_def]

theorem toFeatureTensorMatrix_groodFeatureDiagramHom (n k l d_k d_l : ℕ)
    (α : BrauerGroodDiagram k l n) (i : Fin d_l) (j : Fin d_k) :
    toFeatureTensorMatrix (Fin n) k l d_k d_l
        (groodFeatureDiagramHom n k l d_k d_l α i j).toLinearMap =
      groodFeatureDiagramMatrix n k l d_k d_l α i j := by
  rw [groodFeatureDiagramHom, toLinearMap_featureTensorHom,
    toFeatureTensorMatrix_tensorProduct_map, toLinearMap_intertwiningMapCongr,
    toTensorMatrix_groodDiagramHom, toMatrix_featureUnitHom, groodFeatureDiagramMatrix_def]

private theorem range_sum_elim_prod {A B C α β : Type*} (f : A → α → β → C)
    (g : B → α → β → C) :
    (Set.range fun p : A × α × β ↦ f p.1 p.2.1 p.2.2) ∪
        (Set.range fun q : B × α × β ↦ g q.1 q.2.1 q.2.2) =
      Set.range fun p : (A ⊕ B) × α × β ↦ Sum.elim f g p.1 p.2.1 p.2.2 := by
  ext x; simp only [Set.mem_union, Set.mem_range, Prod.exists, Sum.exists]
  constructor
  · rintro (⟨a, i, j, rfl⟩ | ⟨b, i, j, rfl⟩)
    · exact Or.inl ⟨a, i, j, rfl⟩
    · exact Or.inr ⟨b, i, j, rfl⟩
  · rintro (⟨a, i, j, rfl⟩ | ⟨b, i, j, rfl⟩)
    · exact Or.inl ⟨a, i, j, rfl⟩
    · exact Or.inr ⟨b, i, j, rfl⟩

/-- **Section 7.1 spanning theorem for $SO(n)$ (Eq. (38))**:
`{ E_{β, i, j} } ∪ { H_{α, i, j} }` spans
`Hom_{SO(n)}((ℝ^n)^{⊗ k} ⊗ ℝ^{d_k}, (ℝ^n)^{⊗ l} ⊗ ℝ^{d_l})`. -/
theorem span_specialOrthogonalFeatureDiagramHom_eq (n k l d_k d_l : ℕ) :
    Submodule.span ℝ
        ((Set.range fun p : BrauerDiagramKL k l × Fin d_l × Fin d_k ↦
            specialOrthogonalFeatureBrauerHom n k l d_k d_l p.1 p.2.1 p.2.2) ∪
          (Set.range fun q : BrauerGroodDiagram k l n × Fin d_l × Fin d_k ↦
            groodFeatureDiagramHom n k l d_k d_l q.1 q.2.1 q.2.2)) =
      ⊤ := by
  have hsum : Submodule.span ℝ (Set.range fun d : BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n ↦
      Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l) d) = ⊤ := by
    rw [Set.Sum.elim_range]; exact span_specialOrthogonalDiagramHom_eq_top n k l
  have hfn : (fun p : (BrauerDiagramKL k l ⊕ BrauerGroodDiagram k l n) × Fin d_l × Fin d_k ↦
      Sum.elim (specialOrthogonalFeatureBrauerHom n k l d_k d_l)
        (groodFeatureDiagramHom n k l d_k d_l) p.1 p.2.1 p.2.2) =
      fun p ↦ featureTensorHom (stdSpecialOrthogonalRep n) k l d_k d_l p.2.1 p.2.2
        (intertwiningMapCongr (specialOrthogonalTensorRep_def n k)
          (specialOrthogonalTensorRep_def n l)
          (Sum.elim (specialOrthogonalBrauerHom n k l) (groodDiagramHom n k l) p.1)) := by
    ext ⟨β | α, i, j⟩ <;> rfl
  rw [range_sum_elim_prod, hfn]
  exact span_featureDiagramHom_eq_of_span (specialOrthogonalTensorRep_def n k)
    (specialOrthogonalTensorRep_def n l) _ hsum

theorem span_specialOrthogonalFeatureDiagramMatrix_eq (n k l d_k d_l : ℕ) :
    Submodule.span ℝ
        ((Set.range fun p : BrauerDiagramKL k l × Fin d_l × Fin d_k ↦
            orthogonalFeatureDiagramMatrix n k l d_k d_l p.1 p.2.1 p.2.2) ∪
          (Set.range fun q : BrauerGroodDiagram k l n × Fin d_l × Fin d_k ↦
            groodFeatureDiagramMatrix n k l d_k d_l q.1 q.2.1 q.2.2)) =
      Submodule.map ((toFeatureTensorMatrix (Fin n) k l d_k d_l).toLinearMap.comp
        ((Submodule.subtype (homLinearSubmodule
          (featureTensorRep (stdSpecialOrthogonalRep n) k d_k)
          (featureTensorRep (stdSpecialOrthogonalRep n) l d_l))).comp
          (intertwiningMapLinearEquivHomSubmodule
            (featureTensorRep (stdSpecialOrthogonalRep n) k d_k)
            (featureTensorRep (stdSpecialOrthogonalRep n) l d_l)).toLinearMap)) ⊤ := by
  have h2 := span_specialOrthogonalFeatureDiagramHom_eq n k l d_k d_l
  rw [range_sum_elim_prod] at h2 ⊢
  refine span_featureDiagramMatrix_eq_of_span _ _ h2 fun ⟨d, i, j⟩ ↦ ?_
  rcases d with β | α
  · exact toFeatureTensorMatrix_specialOrthogonalFeatureBrauerHom n k l d_k d_l β i j
  · exact toFeatureTensorMatrix_groodFeatureDiagramHom n k l d_k d_l α i j

end Papers.arxiv_2212_08630
