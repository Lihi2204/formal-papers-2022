module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Yaras, Peng Wang, Zhihui Zhu, Laura
   Balzano, Qing Qu, "Neural Collapse with Normalized Features: A Geometric Analysis over the
   Riemannian Manifold", arXiv:2209.09211 (v2), https://arxiv.org/abs/2209.09211. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.RiemannianGradient.ObliqueManifold
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

/-!
# Problem Formulation, Riemannian Carriers, and Neural Collapse Definitions (`arXiv:2209.09211v2`)

This module formalizes the unconstrained feature model (UFM) with spherical constraints over the
product of oblique manifolds, the cross-entropy (CE) objective and auxiliary losses (focal, label
smoothing, and supervised contrastive), class-mean matrices, the Neural Collapse conditions
(`NC1`, `NC2`, `NC3`), and the criticality multipliers `α` and `β` from Sections 2–4 and the
Appendix of Yaras, Wang, Zhu, Balzano, and Qu (`arXiv:2209.09211v2`).

## Main declarations

- `Papers.arxiv_2209_09211.sampleIdx`, `Papers.arxiv_2209_09211.sampleClass`,
  `Papers.arxiv_2209_09211.sampleWithin`, `Papers.arxiv_2209_09211.sampleSlice`,
  `Papers.arxiv_2209_09211.replicateColumns`: balanced `N = K * n` class-sample indexing,
  slice extraction `H^i`, and `n`-fold column replication `Q ⊗ 1_nᵀ`.
- `Papers.arxiv_2209_09211.ObliqueSpace`, `Papers.arxiv_2209_09211.UFMManifold`,
  `Papers.arxiv_2209_09211.pointMatrix`, `Papers.arxiv_2209_09211.mkObliquePoint`,
  `Papers.arxiv_2209_09211.tangentMatrix`, `Papers.arxiv_2209_09211.IsObliqueTangentMatrix`,
  `Papers.arxiv_2209_09211.mkObliqueTangent`: canonical oblique-manifold and product-manifold
  carriers and matrix bridges.
- `Papers.arxiv_2209_09211.ceLoss`, `Papers.arxiv_2209_09211.logitObjective`,
  `Papers.arxiv_2209_09211.ceAmbientObjective`, `Papers.arxiv_2209_09211.ceManifoldObjective`,
  `Papers.arxiv_2209_09211.ceUnnormalizedObjective`, `Papers.arxiv_2209_09211.ceBarObjective`,
  `Papers.arxiv_2209_09211.ceBarManifoldObjective`, `Papers.arxiv_2209_09211.focalLoss`,
  `Papers.arxiv_2209_09211.labelSmoothingLoss`,
  `Papers.arxiv_2209_09211.labelSmoothingAmbientObjective`,
  `Papers.arxiv_2209_09211.supervisedContrastiveObjective`: main and auxiliary UFM losses.
- `Papers.arxiv_2209_09211.classMean`, `Papers.arxiv_2209_09211.classMeanMatrix`,
  `Papers.arxiv_2209_09211.simplexETFGram`, `Papers.arxiv_2209_09211.VariabilityCollapse`,
  `Papers.arxiv_2209_09211.FormsSphereSimplexETF`,
  `Papers.arxiv_2209_09211.ConvergenceToSimplexETF`,
  `Papers.arxiv_2209_09211.ConvergenceToSelfDuality`,
  `Papers.arxiv_2209_09211.SatisfiesNeuralCollapse`, `Papers.arxiv_2209_09211.ceOptimalValue`,
  `Papers.arxiv_2209_09211.landscapeTempBound`: Neural Collapse predicates and landscape bounds.
- `Papers.arxiv_2209_09211.logitGradMatrix`, `Papers.arxiv_2209_09211.alphaVec`,
  `Papers.arxiv_2209_09211.betaVec`: Euclidean logit gradient `G = ∇g(M)` and radial multipliers.

## Source correspondence

- `Sections_revised_main/formulation.tex`, lines 18–76 (`\label{P:1}`, `\label{eq:ce-loss func}`):
  `ceLoss`, `ceUnnormalizedObjective`, `ceUnnormalizedObjective_smul_left`, `ObliqueSpace`,
  `UFMManifold`, `IsObliqueTangentMatrix`, `logitObjective`, `ceAmbientObjective`,
  `ceManifoldObjective`.
- `Sections_revised_main/results.tex`, lines 6–29 (`\label{eqn:H-mean}`, `\label{thm:ce optim}`)
  and line 47 (`\label{thm:ce landscape}`): `classMean`, `classMeanMatrix`, `simplexETFGram`,
  `VariabilityCollapse`, `FormsSphereSimplexETF`, `ConvergenceToSimplexETF`,
  `ConvergenceToSelfDuality`, `SatisfiesNeuralCollapse`, `ceOptimalValue`, `landscapeTempBound`.
- `Sections_revised_main/experiments.tex`, lines 107–142 (`\label{eq:general loss func}`,
  `\label{eq:sc loss func}`): `focalLoss`, `labelSmoothingLoss`,
  `labelSmoothingAmbientObjective`, `supervisedContrastiveObjective`.
- `Sections_revised_main/appendix.tex`, lines 147, 177–190 (`\label{eq:f bar}`,
  `\label{eq:f sum}`), 279–293 (`\label{eq:M grad}`, `\label{eqn:gradient-CE}`), and 315–317
  (`\label{def:alpha beta}`): `ceLoss_eq_logSumExp_sub`, `sampleSlice`, `replicateColumns`,
  `ceBarObjective`, `ceAmbientObjective_eq_avg_slices`, `logitGradMatrix`, `alphaVec`, `betaVec`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09211

open Bundle Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix TauCeti

/-! ### Balanced Sample Indexing (`N = K * n`) -/

/-- Maps a class index `k : Fin K` and within-class sample index `i : Fin n` to the flat column
index in `Fin (K * n)` via `finProdFinEquiv`, ordering samples into contiguous class blocks
`H = [H₁, …, H_K]` (`Sections_revised_main/formulation.tex`, lines 28–33). -/
def sampleIdx (K n : ℕ) (k : Fin K) (i : Fin n) : Fin (K * n) :=
  finProdFinEquiv (k, i)

theorem sampleIdx_def (K n : ℕ) (k : Fin K) (i : Fin n) :
    sampleIdx K n k i = finProdFinEquiv (k, i) := by
  rw [sampleIdx]

/-- Extracts the class label `k : Fin K` of a flat sample index `idx : Fin (K * n)`. -/
def sampleClass {K n : ℕ} (idx : Fin (K * n)) : Fin K :=
  (finProdFinEquiv.symm idx).1

theorem sampleClass_def {K n : ℕ} (idx : Fin (K * n)) :
    sampleClass idx = (finProdFinEquiv.symm idx).1 := by
  rw [sampleClass]

/-- Extracts the within-class sample index `i : Fin n` of `idx : Fin (K * n)`. -/
def sampleWithin {K n : ℕ} (idx : Fin (K * n)) : Fin n :=
  (finProdFinEquiv.symm idx).2

theorem sampleWithin_def {K n : ℕ} (idx : Fin (K * n)) :
    sampleWithin idx = (finProdFinEquiv.symm idx).2 := by
  rw [sampleWithin]

@[simp]
theorem sampleClass_sampleIdx {K n : ℕ} (k : Fin K) (i : Fin n) :
    sampleClass (sampleIdx K n k i) = k := by
  simp [sampleIdx, sampleClass]

@[simp]
theorem sampleWithin_sampleIdx {K n : ℕ} (k : Fin K) (i : Fin n) :
    sampleWithin (sampleIdx K n k i) = i := by
  simp [sampleIdx, sampleWithin]

@[simp]
theorem sampleIdx_sampleClass_sampleWithin {K n : ℕ} (idx : Fin (K * n)) :
    sampleIdx K n (sampleClass idx) (sampleWithin idx) = idx := by
  rw [sampleIdx, sampleClass, sampleWithin, Prod.mk.eta, Equiv.apply_symm_apply]

/-- Uncurried `sampleIdx K n` is injective on `Fin K × Fin n`. -/
theorem sampleIdx_injective (K n : ℕ) :
    Function.Injective (Function.uncurry (sampleIdx K n)) := by
  intro p q hpq
  simpa [sampleIdx] using finProdFinEquiv.injective hpq

/-- Reindexes a sum over all `N = K * n` samples as an outer sum over classes `k : Fin K` and an
inner sum over within-class samples `i : Fin n`. -/
theorem sum_fin_mul_eq_sum_classes {α : Type*} [AddCommMonoid α] {K n : ℕ}
    (f : Fin (K * n) → α) :
    ∑ idx : Fin (K * n), f idx = ∑ k : Fin K, ∑ i : Fin n, f (sampleIdx K n k i) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

/-- Reindexes a sum over `N = K * n` samples as an outer sum over `i : Fin n` and an inner sum
over `k : Fin K`. -/
theorem sum_fin_mul_eq_sum_slices {α : Type*} [AddCommMonoid α] {K n : ℕ}
    (f : Fin (K * n) → α) :
    ∑ idx : Fin (K * n), f idx = ∑ i : Fin n, ∑ k : Fin K, f (sampleIdx K n k i) := by
  rw [sum_fin_mul_eq_sum_classes, Finset.sum_comm]

/-- Extracts the `i`-th cross-class slice `H^i = [h_{1,i}, …, h_{K,i}] ∈ ℝ^{d × K}` from
`H ∈ ℝ^{d × (K * n)}` (`Sections_revised_main/appendix.tex`, lines 177–182). -/
def sampleSlice {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) (i : Fin n) :
    Matrix (Fin d) (Fin K) ℝ :=
  Matrix.of fun r k ↦ H r (sampleIdx K n k i)

theorem sampleSlice_def {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) (i : Fin n) :
    sampleSlice H i = Matrix.of fun r k ↦ H r (sampleIdx K n k i) := by
  rw [sampleSlice]

@[simp]
theorem sampleSlice_apply {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) (i : Fin n)
    (r : Fin d) (k : Fin K) :
    sampleSlice H i r k = H r (sampleIdx K n k i) := by
  simp [sampleSlice]

@[simp]
theorem frameCol_sampleSlice {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) (i : Fin n)
    (k : Fin K) :
    Matrix.frameCol (sampleSlice H i) k = Matrix.frameCol H (sampleIdx K n k i) := by
  ext r
  simp [Matrix.frameCol_apply]

/-- Every cross-class slice `sampleSlice H i` of an oblique matrix `H` is oblique. -/
theorem sampleSlice_isOblique {d K n : ℕ} {H : Matrix (Fin d) (Fin (K * n)) ℝ}
    (hH : Matrix.IsOblique H) (i : Fin n) :
    Matrix.IsOblique (sampleSlice H i) := by
  rw [Matrix.isOblique_iff] at hH ⊢
  intro k
  simpa using hH (sampleIdx K n k i)

/-- Replicates the columns of `Q ∈ ℝ^{d × K}` `n` times per class to form `Q ⊗ 1_nᵀ ∈ ℝ^{d × K n}`.
-/
def replicateColumns (n : ℕ) {d K : ℕ} (Q : Matrix (Fin d) (Fin K) ℝ) :
    Matrix (Fin d) (Fin (K * n)) ℝ :=
  Matrix.of fun r idx ↦ Q r (sampleClass idx)

theorem replicateColumns_def (n : ℕ) {d K : ℕ} (Q : Matrix (Fin d) (Fin K) ℝ) :
    replicateColumns n Q = Matrix.of fun r idx ↦ Q r (sampleClass idx) := by
  rw [replicateColumns]

@[simp]
theorem replicateColumns_apply (n : ℕ) {d K : ℕ} (Q : Matrix (Fin d) (Fin K) ℝ)
    (r : Fin d) (idx : Fin (K * n)) :
    replicateColumns n Q r idx = Q r (sampleClass idx) := by
  simp [replicateColumns]

@[simp]
theorem frameCol_replicateColumns (n : ℕ) {d K : ℕ} (Q : Matrix (Fin d) (Fin K) ℝ)
    (idx : Fin (K * n)) :
    Matrix.frameCol (replicateColumns n Q) idx = Matrix.frameCol Q (sampleClass idx) := by
  ext r
  simp [Matrix.frameCol_apply]

@[simp]
theorem sampleSlice_replicateColumns {d K n : ℕ} (Q : Matrix (Fin d) (Fin K) ℝ) (i : Fin n) :
    sampleSlice (replicateColumns n Q) i = Q := by
  ext r k
  simp

/-- Column replication preserves `Matrix.IsOblique`. -/
theorem replicateColumns_isOblique {d K n : ℕ} {Q : Matrix (Fin d) (Fin K) ℝ}
    (hQ : Matrix.IsOblique Q) :
    Matrix.IsOblique (replicateColumns n Q) := by
  rw [Matrix.isOblique_iff] at hQ ⊢
  intro idx
  simpa using hQ (sampleClass idx)

/-! ### Oblique Manifold & Product UFM Manifold Carriers -/

/-- The oblique manifold `OB(d, m)` of `d × m` real matrices with unit-norm columns, realized as
the smooth Riemannian submanifold `Optimization.obliqueManifold (EuclideanSpace ℝ (Fin d)) (Fin m)`
(`Sections_revised_main/formulation.tex`, line 48). -/
abbrev ObliqueSpace (d m : ℕ) : Type :=
  Optimization.obliqueManifold (EuclideanSpace ℝ (Fin d)) (Fin m)

/-- Model with corners on `ObliqueSpace d m`. -/
abbrev obliqueSpaceModel (d m : ℕ) :=
  Optimization.obliqueModel (EuclideanSpace ℝ (Fin d)) (Fin m)

/-- The product Riemannian manifold `OB(d, K) × OB(d, K * n)` for the unconstrained feature model
with normalized classifiers and features. -/
abbrev UFMManifold (d K n : ℕ) : Type :=
  ObliqueSpace d K × ObliqueSpace d (K * n)

/-- Product model with corners on `UFMManifold d K n`. -/
abbrev ufmModel (d K n : ℕ) :=
  (obliqueSpaceModel d K).prod (obliqueSpaceModel d (K * n))

/-- Underlying `d × m` real matrix of a point `X : ObliqueSpace d m`. -/
def pointMatrix {d m : ℕ} (X : ObliqueSpace d m) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.ofObliqueAmbient X.1

theorem pointMatrix_def {d m : ℕ} (X : ObliqueSpace d m) :
    pointMatrix X = Matrix.ofObliqueAmbient X.1 := by
  rw [pointMatrix]

@[simp]
theorem pointMatrix_apply {d m : ℕ} (X : ObliqueSpace d m) (r : Fin d) (j : Fin m) :
    pointMatrix X r j = X.1.ofLp j r := by
  simp [pointMatrix]

@[simp]
theorem frameCol_pointMatrix {d m : ℕ} (X : ObliqueSpace d m) (j : Fin m) :
    Matrix.frameCol (pointMatrix X) j = X.1.ofLp j := by
  simp [pointMatrix]

@[simp]
theorem toObliqueAmbient_pointMatrix {d m : ℕ} (X : ObliqueSpace d m) :
    Matrix.toObliqueAmbient (pointMatrix X) = X.1 := by
  simp [pointMatrix]

/-- Every point in `ObliqueSpace d m` has an oblique underlying matrix. -/
theorem pointMatrix_isOblique {d m : ℕ} (X : ObliqueSpace d m) :
    Matrix.IsOblique (pointMatrix X) :=
  Matrix.toObliqueAmbient_mem_obliqueManifold_iff.1 (by simp)

/-- Every column of `pointMatrix X` has unit Euclidean norm. -/
theorem norm_frameCol_pointMatrix {d m : ℕ} (X : ObliqueSpace d m) (j : Fin m) :
    ‖Matrix.frameCol (pointMatrix X) j‖ = 1 :=
  Matrix.isOblique_iff.1 (pointMatrix_isOblique X) j

/-- Every diagonal entry of `(pointMatrix X)ᵀ * pointMatrix X` equals `1`. -/
theorem diag_transpose_mul_pointMatrix {d m : ℕ} (X : ObliqueSpace d m) (j : Fin m) :
    ((pointMatrix X)ᵀ * pointMatrix X).diag j = 1 :=
  congrFun (Matrix.isOblique_iff_diag_transpose_mul_self.1 (pointMatrix_isOblique X)) j

/-- Constructs a point in `ObliqueSpace d m` from `Z : Matrix (Fin d) (Fin m) ℝ` and a proof of
`Matrix.IsOblique Z`. -/
def mkObliquePoint {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ) (hZ : Matrix.IsOblique Z) :
    ObliqueSpace d m :=
  ⟨Matrix.toObliqueAmbient Z, Matrix.toObliqueAmbient_mem_obliqueManifold_iff.2 hZ⟩

@[simp]
theorem coe_mkObliquePoint {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ) (hZ : Matrix.IsOblique Z) :
    (mkObliquePoint Z hZ).1 = Matrix.toObliqueAmbient Z := by
  rw [mkObliquePoint]

@[simp]
theorem pointMatrix_mkObliquePoint {d m : ℕ} (Z : Matrix (Fin d) (Fin m) ℝ)
    (hZ : Matrix.IsOblique Z) :
    pointMatrix (mkObliquePoint Z hZ) = Z := by
  simp [pointMatrix]

/-- Extensionality of points in `ObliqueSpace d m` via `pointMatrix`. -/
theorem ObliqueSpace.ext_pointMatrix {d m : ℕ} {X Y : ObliqueSpace d m}
    (h : pointMatrix X = pointMatrix Y) : X = Y := by
  apply Subtype.ext
  rw [← toObliqueAmbient_pointMatrix X, ← toObliqueAmbient_pointMatrix Y, h]

/-- Matrix representation of an intrinsic tangent vector
`v : TangentSpace (obliqueSpaceModel d m) X`. -/
def tangentMatrix {d m : ℕ} {X : ObliqueSpace d m}
    (v : TangentSpace (obliqueSpaceModel d m) X) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.ofObliqueAmbient
    (mvfderiv (obliqueSpaceModel d m)
      ((↑) : ObliqueSpace d m → WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) X v)

theorem tangentMatrix_def {d m : ℕ} {X : ObliqueSpace d m}
    (v : TangentSpace (obliqueSpaceModel d m) X) :
    tangentMatrix v =
      Matrix.ofObliqueAmbient
        (mvfderiv (obliqueSpaceModel d m)
          ((↑) : ObliqueSpace d m → WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) X v) := by
  rw [tangentMatrix]

@[simp]
theorem toObliqueAmbient_tangentMatrix {d m : ℕ} {X : ObliqueSpace d m}
    (v : TangentSpace (obliqueSpaceModel d m) X) :
    Matrix.toObliqueAmbient (tangentMatrix v) =
      mvfderiv (obliqueSpaceModel d m)
        ((↑) : ObliqueSpace d m → WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) X v := by
  rw [tangentMatrix, Matrix.toObliqueAmbient_ofObliqueAmbient]

@[simp]
theorem frameCol_tangentMatrix {d m : ℕ} {X : ObliqueSpace d m}
    (v : TangentSpace (obliqueSpaceModel d m) X) (j : Fin m) :
    Matrix.frameCol (tangentMatrix v) j =
      (mvfderiv (obliqueSpaceModel d m)
        ((↑) : ObliqueSpace d m → WithLp 2 (Fin m → EuclideanSpace ℝ (Fin d))) X v).ofLp j := by
  rw [tangentMatrix, Matrix.frameCol_ofObliqueAmbient]

/-- Matrix tangent-space condition `diag(Xᵀ Z) = 0` on `ℝ^{d × m}`
(`Sections_revised_main/formulation.tex`, line 69; `appendix.tex`, line 61). -/
def IsObliqueTangentMatrix {d m : ℕ} (X Z : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  (Xᵀ * Z).diag = 0

theorem isObliqueTangentMatrix_def {d m : ℕ} (X Z : Matrix (Fin d) (Fin m) ℝ) :
    IsObliqueTangentMatrix X Z = ((Xᵀ * Z).diag = 0) := by
  rw [IsObliqueTangentMatrix]

@[simp]
theorem isObliqueTangentMatrix_iff {d m : ℕ} {X Z : Matrix (Fin d) (Fin m) ℝ} :
    IsObliqueTangentMatrix X Z ↔ ∀ j : Fin m, ⟪Matrix.frameCol X j, Matrix.frameCol Z j⟫_ℝ = 0 := by
  rw [IsObliqueTangentMatrix, funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Pi.zero_apply, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    PiLp.inner_apply, Matrix.frameCol_apply, RCLike.inner_apply, conj_trivial]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · convert h using 1
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _

/-- The matrix of any intrinsic tangent vector satisfies `IsObliqueTangentMatrix`. -/
theorem tangentMatrix_isObliqueTangentMatrix {d m : ℕ} {X : ObliqueSpace d m}
    (v : TangentSpace (obliqueSpaceModel d m) X) :
    IsObliqueTangentMatrix (pointMatrix X) (tangentMatrix v) := by
  rw [isObliqueTangentMatrix_iff]
  intro j
  rw [frameCol_pointMatrix, frameCol_tangentMatrix]
  exact Optimization.inner_ofLp_mvfderiv_coe_obliqueManifold X v j

/-- Lifts a matrix `Z : Matrix (Fin d) (Fin m) ℝ` satisfying
`IsObliqueTangentMatrix (pointMatrix X) Z` to `TangentSpace (obliqueSpaceModel d m) X`. -/
def mkObliqueTangent {d m : ℕ} (X : ObliqueSpace d m) (Z : Matrix (Fin d) (Fin m) ℝ)
    (hZ : IsObliqueTangentMatrix (pointMatrix X) Z) :
    TangentSpace (obliqueSpaceModel d m) X :=
  (Optimization.obliqueTangentEquiv X).symm
    ⟨Matrix.toObliqueAmbient Z, by
      rw [Optimization.mem_obliqueTangentSubmodule_iff]
      intro j
      simpa using isObliqueTangentMatrix_iff.1 hZ j⟩

@[simp]
theorem tangentMatrix_mkObliqueTangent {d m : ℕ} (X : ObliqueSpace d m)
    (Z : Matrix (Fin d) (Fin m) ℝ) (hZ : IsObliqueTangentMatrix (pointMatrix X) Z) :
    tangentMatrix (mkObliqueTangent X Z hZ) = Z := by
  rw [tangentMatrix, mkObliqueTangent, Optimization.mvfderiv_coe_obliqueTangentEquiv_symm]
  simp

@[simp]
theorem tangentMatrix_zero {d m : ℕ} (X : ObliqueSpace d m) :
    tangentMatrix (0 : TangentSpace (obliqueSpaceModel d m) X) = 0 := by
  ext r j
  rw [tangentMatrix, map_zero, Matrix.ofObliqueAmbient_apply]
  rfl

/-- `tangentMatrix` is injective on `TangentSpace (obliqueSpaceModel d m) X`. -/
theorem tangentMatrix_injective {d m : ℕ} (X : ObliqueSpace d m) :
    Function.Injective (tangentMatrix (X := X)) := by
  intro v w hvw
  apply Optimization.injective_mvfderiv_coe_obliqueManifold X
  have h := congrArg Matrix.toObliqueAmbient hvw
  rwa [toObliqueAmbient_tangentMatrix, toObliqueAmbient_tangentMatrix] at h

/-! ### Cross-Entropy and Auxiliary Loss Functions -/

/-- Cross-entropy sample loss `L_CE(z, y_k) = -log(exp(z_k) / ∑_ℓ exp(z_ℓ))`
(`Sections_revised_main/formulation.tex`, line 18). -/
def ceLoss {K : ℕ} (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  -Real.log (Real.exp (z k) / ∑ ℓ : Fin K, Real.exp (z ℓ))

theorem ceLoss_def {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    ceLoss z k = -Real.log (Real.exp (z k) / ∑ ℓ : Fin K, Real.exp (z ℓ)) := by
  rw [ceLoss]

/-- Equivalence `L_CE(z, y_k) = log(∑_ℓ exp(z_ℓ)) - z_k` (`appendix.tex`, line 147). -/
theorem ceLoss_eq_logSumExp_sub {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    ceLoss z k = Finset.univ.logSumExp z - z k := by
  have hs : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
  have hpos : 0 < ∑ ℓ : Fin K, Real.exp (z ℓ) := Finset.sum_exp_pos hs z
  rw [ceLoss, Real.log_div (Real.exp_ne_zero _) hpos.ne', Real.log_exp, Finset.logSumExp_def]
  ring

/-- Logit-matrix CE objective `g(M) = (1 / N) ∑_{k=1}^K ∑_{i=1}^n L_CE(m_{k,i}, y_k)`. -/
def logitObjective (K n : ℕ) (M : Matrix (Fin K) (Fin (K * n)) ℝ) : ℝ :=
  ((K * n : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin K, ∑ i : Fin n, ceLoss (Matrix.frameCol M (sampleIdx K n k i)) k

theorem logitObjective_def (K n : ℕ) (M : Matrix (Fin K) (Fin (K * n)) ℝ) :
    logitObjective K n M =
      ((K * n : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ i : Fin n, ceLoss (Matrix.frameCol M (sampleIdx K n k i)) k := by
  rw [logitObjective]

/-- Flat-sample sum expression for `logitObjective K n M`. -/
theorem logitObjective_eq_sum_samples (K n : ℕ) (M : Matrix (Fin K) (Fin (K * n)) ℝ) :
    logitObjective K n M =
      ((K * n : ℕ) : ℝ)⁻¹ *
        ∑ idx : Fin (K * n), ceLoss (Matrix.frameCol M idx) (sampleClass idx) := by
  rw [logitObjective, sum_fin_mul_eq_sum_classes]
  simp

/-- Ambient UFM CE objective `f(W, H) = (1 / N) ∑_{k=1}^K ∑_{i=1}^n L_CE(τ Wᵀ h_{k,i}, y_k)`. -/
def ceAmbientObjective {d K n : ℕ} (τ : ℝ) (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) : ℝ :=
  logitObjective K n (τ • (Wᵀ * H))

theorem ceAmbientObjective_def {d K n : ℕ} (τ : ℝ) (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    ceAmbientObjective τ W H = logitObjective K n (τ • (Wᵀ * H)) := by
  rw [ceAmbientObjective]

/-- Riemannian UFM CE objective `f : OB(d, K) × OB(d, K * n) → ℝ` over the product of oblique
manifolds. -/
def ceManifoldObjective (d K n : ℕ) (τ : ℝ) (p : UFMManifold d K n) : ℝ :=
  ceAmbientObjective τ (pointMatrix p.1) (pointMatrix p.2)

theorem ceManifoldObjective_def (d K n : ℕ) (τ : ℝ) (p : UFMManifold d K n) :
    ceManifoldObjective d K n τ p = ceAmbientObjective τ (pointMatrix p.1) (pointMatrix p.2) := by
  rw [ceManifoldObjective]

/-- Unnormalized classifier objective `(1 / N) ∑_{k,i} L_CE(Wᵀ h_{k,i}, y_k)` where `‖w_k‖ = τ` and
`‖h_{k,i}‖ = 1`. -/
def ceUnnormalizedObjective {d K n : ℕ} (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) : ℝ :=
  logitObjective K n (Wᵀ * H)

theorem ceUnnormalizedObjective_def {d K n : ℕ} (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    ceUnnormalizedObjective W H = logitObjective K n (Wᵀ * H) := by
  rw [ceUnnormalizedObjective]

/-- Absorbing the classifier norm `τ` into `ceAmbientObjective` (`formulation.tex`, line 44). -/
theorem ceUnnormalizedObjective_smul_left {d K n : ℕ} (τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    ceUnnormalizedObjective (τ • W) H = ceAmbientObjective τ W H := by
  simp [ceUnnormalizedObjective, ceAmbientObjective]

/-- Single-slice CE objective `\bar{f}(W, Q) = (1 / K) ∑_{k=1}^K L_CE(τ Wᵀ q_k, y_k)`. -/
def ceBarObjective {d K : ℕ} (τ : ℝ) (W Q : Matrix (Fin d) (Fin K) ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ceLoss (Matrix.frameCol (τ • (Wᵀ * Q)) k) k

theorem ceBarObjective_def {d K : ℕ} (τ : ℝ) (W Q : Matrix (Fin d) (Fin K) ℝ) :
    ceBarObjective τ W Q =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ceLoss (Matrix.frameCol (τ • (Wᵀ * Q)) k) k := by
  rw [ceBarObjective]

/-- Manifold version of `\bar{f}` on `OB(d, K) × OB(d, K)`. -/
def ceBarManifoldObjective (d K : ℕ) (τ : ℝ) (p : ObliqueSpace d K × ObliqueSpace d K) : ℝ :=
  ceBarObjective τ (pointMatrix p.1) (pointMatrix p.2)

theorem ceBarManifoldObjective_def (d K : ℕ) (τ : ℝ)
    (p : ObliqueSpace d K × ObliqueSpace d K) :
    ceBarManifoldObjective d K τ p = ceBarObjective τ (pointMatrix p.1) (pointMatrix p.2) := by
  rw [ceBarManifoldObjective]

/-- Slice decomposition `f(W, H) = (1 / n) ∑_{i=1}^n \bar{f}(W, H^i)`. -/
theorem ceAmbientObjective_eq_avg_slices {d K n : ℕ} (τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    ceAmbientObjective τ W H = (n : ℝ)⁻¹ * ∑ i : Fin n, ceBarObjective τ W (sampleSlice H i) := by
  rw [ceAmbientObjective, logitObjective, Finset.sum_comm]
  have hsum :
      ∑ i : Fin n, ceBarObjective τ W (sampleSlice H i) =
        (K : ℝ)⁻¹ *
          ∑ i : Fin n, ∑ k : Fin K,
            ceLoss (Matrix.frameCol (τ • (Wᵀ * H)) (sampleIdx K n k i)) k := by
    simp only [ceBarObjective]
    rw [← Finset.mul_sum]
    congr 1
  rw [hsum, ← mul_assoc, mul_comm (n : ℝ)⁻¹ (K : ℝ)⁻¹, ← mul_inv, ← Nat.cast_mul]

/-- Focal loss `L_FL(z, y_k) = -(1 - softmax(z)_k)^γ log(softmax(z)_k)`
(`Sections_revised_main/experiments.tex`, line 113). -/
def focalLoss {K : ℕ} (γ : ℝ) (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  (1 - Finset.univ.softmax z k) ^ γ * ceLoss z k

theorem focalLoss_def {K : ℕ} (γ : ℝ) (z : Fin K → ℝ) (k : Fin K) :
    focalLoss γ z k = (1 - Finset.univ.softmax z k) ^ γ * ceLoss z k := by
  rw [focalLoss]

@[simp]
theorem focalLoss_zero {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    focalLoss 0 z k = ceLoss z k := by
  simp [focalLoss]

/-- Label-smoothing sample loss `L_LS(z, y_k)` with smoothing parameter `α`
(`Sections_revised_main/experiments.tex`, line 124). -/
def labelSmoothingLoss {K : ℕ} (α : ℝ) (z : Fin K → ℝ) (k : Fin K) : ℝ :=
  (1 - ((K : ℝ) - 1) / (K : ℝ) * α) * ceLoss z k +
    α / (K : ℝ) * ∑ j ∈ Finset.univ.erase k, ceLoss z j

theorem labelSmoothingLoss_def {K : ℕ} (α : ℝ) (z : Fin K → ℝ) (k : Fin K) :
    labelSmoothingLoss α z k =
      (1 - ((K : ℝ) - 1) / (K : ℝ) * α) * ceLoss z k +
        α / (K : ℝ) * ∑ j ∈ Finset.univ.erase k, ceLoss z j := by
  rw [labelSmoothingLoss]

@[simp]
theorem labelSmoothingLoss_zero {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    labelSmoothingLoss 0 z k = ceLoss z k := by
  simp [labelSmoothingLoss]

/-- Ambient UFM label-smoothing objective with smoothing parameter `α` and temperature `τ`. -/
def labelSmoothingAmbientObjective {d K n : ℕ} (α τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) : ℝ :=
  ((K * n : ℕ) : ℝ)⁻¹ *
    ∑ k : Fin K, ∑ i : Fin n,
      labelSmoothingLoss α (Matrix.frameCol (τ • (Wᵀ * H)) (sampleIdx K n k i)) k

theorem labelSmoothingAmbientObjective_def {d K n : ℕ} (α τ : ℝ)
    (W : Matrix (Fin d) (Fin K) ℝ) (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    labelSmoothingAmbientObjective α τ W H =
      ((K * n : ℕ) : ℝ)⁻¹ *
        ∑ k : Fin K, ∑ i : Fin n,
          labelSmoothingLoss α (Matrix.frameCol (τ • (Wᵀ * H)) (sampleIdx K n k i)) k := by
  rw [labelSmoothingAmbientObjective]

/-- Supervised contrastive UFM objective `f_SC(H)`. -/
def supervisedContrastiveObjective {d K n : ℕ} (τ : ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) : ℝ :=
  -(((K * n : ℕ) : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ idx : Fin (K * n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K * n) ↦ j ≠ idx ∧ sampleClass j = sampleClass idx),
        Real.log
          (Real.exp (τ ^ 2 * ⟪Matrix.frameCol H idx, Matrix.frameCol H j⟫_ℝ) /
            ∑ ℓ ∈ Finset.univ.erase idx,
              Real.exp (τ ^ 2 * ⟪Matrix.frameCol H idx, Matrix.frameCol H ℓ⟫_ℝ))

theorem supervisedContrastiveObjective_def {d K n : ℕ} (τ : ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    supervisedContrastiveObjective τ H =
      -(((K * n : ℕ) : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ idx : Fin (K * n),
          ∑ j ∈ Finset.univ.filter
              (fun j : Fin (K * n) ↦ j ≠ idx ∧ sampleClass j = sampleClass idx),
            Real.log
              (Real.exp (τ ^ 2 * ⟪Matrix.frameCol H idx, Matrix.frameCol H j⟫_ℝ) /
                ∑ ℓ ∈ Finset.univ.erase idx,
                  Real.exp (τ ^ 2 * ⟪Matrix.frameCol H idx, Matrix.frameCol H ℓ⟫_ℝ)) := by
  rw [supervisedContrastiveObjective]

/-! ### Class Means, Neural Collapse (`NC1`–`NC3`), and Landscape Parameters -/

/-- Class-mean feature vector `h̄_k = (1 / n) ∑_{i=1}^n h_{k,i} ∈ ℝ^d`. -/
def classMean {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) (k : Fin K) :
    EuclideanSpace ℝ (Fin d) :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.frameCol H (sampleIdx K n k i)

theorem classMean_def {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) (k : Fin K) :
    classMean H k = (n : ℝ)⁻¹ • ∑ i : Fin n, Matrix.frameCol H (sampleIdx K n k i) := by
  rw [classMean]

/-- Class-mean matrix `H̄ = [h̄_1, …, h̄_K] ∈ ℝ^{d × K}`. -/
def classMeanMatrix {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    Matrix (Fin d) (Fin K) ℝ :=
  Matrix.of fun r k ↦ classMean H k r

theorem classMeanMatrix_def {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    classMeanMatrix H = Matrix.of fun r k ↦ classMean H k r := by
  rw [classMeanMatrix]

@[simp]
theorem frameCol_classMeanMatrix {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) (k : Fin K) :
    Matrix.frameCol (classMeanMatrix H) k = classMean H k := by
  ext r
  simp [classMeanMatrix, Matrix.frameCol_apply]

/-- Gram matrix `(1 / (K - 1)) (K I_K - 1_K 1_Kᵀ)` of a sphere-inscribed `K`-simplex ETF
(`Sections_revised_main/results.tex`, line 25). -/
def simplexETFGram (K : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  ((K : ℝ) - 1)⁻¹ •
    ((K : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) - Matrix.allOnesMatrix (Fin K) (Fin K))

theorem simplexETFGram_def (K : ℕ) :
    simplexETFGram K =
      ((K : ℝ) - 1)⁻¹ •
        ((K : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) - Matrix.allOnesMatrix (Fin K) (Fin K)) := by
  rw [simplexETFGram]

@[simp]
theorem simplexETFGram_apply_self {K : ℕ} (hK : 2 ≤ K) (k : Fin K) :
    simplexETFGram K k k = 1 := by
  have hK1 : ((K : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  rw [simplexETFGram]
  simp [hK1]

@[simp]
theorem simplexETFGram_apply_of_ne {K : ℕ} {j k : Fin K} (hjk : j ≠ k) :
    simplexETFGram K j k = -((K : ℝ) - 1)⁻¹ := by
  rw [simplexETFGram]
  simp [hjk]

/-- `(NC1)` Variability collapse: `h_{k,i} = h̄_k` for all `k ∈ [K]` and `i ∈ [n]`
(`Sections_revised_main/results.tex`, line 22). -/
def VariabilityCollapse {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) : Prop :=
  ∀ (k : Fin K) (i : Fin n), Matrix.frameCol H (sampleIdx K n k i) = classMean H k

@[simp]
theorem variabilityCollapse_iff {d K n : ℕ} {H : Matrix (Fin d) (Fin (K * n)) ℝ} :
    VariabilityCollapse H ↔
      ∀ (k : Fin K) (i : Fin n), Matrix.frameCol H (sampleIdx K n k i) = classMean H k :=
  Iff.rfl

/-- Predicate that `Φ ∈ ℝ^{d × K}` forms a sphere-inscribed simplex ETF:
`Φᵀ Φ = (1 / (K - 1)) (K I_K - 1_K 1_Kᵀ)` and `Φ ∈ OB(d, K)` (`results.tex`, line 25). -/
def FormsSphereSimplexETF {d K : ℕ} (Φ : Matrix (Fin d) (Fin K) ℝ) : Prop :=
  Φᵀ * Φ = simplexETFGram K ∧ Matrix.IsOblique Φ

@[simp]
theorem formsSphereSimplexETF_iff {d K : ℕ} {Φ : Matrix (Fin d) (Fin K) ℝ} :
    FormsSphereSimplexETF Φ ↔ Φᵀ * Φ = simplexETFGram K ∧ Matrix.IsOblique Φ :=
  Iff.rfl

/-- `(NC2)` Convergence to simplex ETF: the class-mean matrix `H̄` satisfies
`FormsSphereSimplexETF` (`Sections_revised_main/results.tex`, lines 23–26). -/
def ConvergenceToSimplexETF {d K n : ℕ} (H : Matrix (Fin d) (Fin (K * n)) ℝ) : Prop :=
  FormsSphereSimplexETF (classMeanMatrix H)

@[simp]
theorem convergenceToSimplexETF_iff {d K n : ℕ} {H : Matrix (Fin d) (Fin (K * n)) ℝ} :
    ConvergenceToSimplexETF H ↔ FormsSphereSimplexETF (classMeanMatrix H) :=
  Iff.rfl

/-- `(NC3)` Convergence to self-duality: `w_k = h̄_k` for all `k ∈ [K]` (`results.tex`, line 27). -/
def ConvergenceToSelfDuality {d K n : ℕ} (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) : Prop :=
  ∀ k : Fin K, Matrix.frameCol W k = classMean H k

@[simp]
theorem convergenceToSelfDuality_iff {d K n : ℕ} {W : Matrix (Fin d) (Fin K) ℝ}
    {H : Matrix (Fin d) (Fin (K * n)) ℝ} :
    ConvergenceToSelfDuality W H ↔ ∀ k : Fin K, Matrix.frameCol W k = classMean H k :=
  Iff.rfl

/-- Joint Neural Collapse configuration `(NC1) ∧ (NC2) ∧ (NC3)`. -/
def SatisfiesNeuralCollapse {d K n : ℕ} (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) : Prop :=
  VariabilityCollapse H ∧ ConvergenceToSimplexETF H ∧ ConvergenceToSelfDuality W H

@[simp]
theorem satisfiesNeuralCollapse_iff {d K n : ℕ} {W : Matrix (Fin d) (Fin K) ℝ}
    {H : Matrix (Fin d) (Fin (K * n)) ℝ} :
    SatisfiesNeuralCollapse W H ↔
      VariabilityCollapse H ∧ ConvergenceToSimplexETF H ∧ ConvergenceToSelfDuality W H :=
  Iff.rfl

/-- Optimal CE loss value `log(1 + (K - 1) exp(-K τ / (K - 1)))`. -/
def ceOptimalValue (K : ℕ) (τ : ℝ) : ℝ :=
  Real.log (1 + ((K : ℝ) - 1) * Real.exp (-(K : ℝ) * τ / ((K : ℝ) - 1)))

theorem ceOptimalValue_def (K : ℕ) (τ : ℝ) :
    ceOptimalValue K τ =
      Real.log (1 + ((K : ℝ) - 1) * Real.exp (-(K : ℝ) * τ / ((K : ℝ) - 1))) := by
  rw [ceOptimalValue]

/-- Temperature upper bound `2 (d - 2) (1 + (K mod 2) / K)⁻¹` used in the landscape analysis. -/
def landscapeTempBound (d K : ℕ) : ℝ :=
  2 * ((d : ℝ) - 2) * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ))⁻¹

theorem landscapeTempBound_def (d K : ℕ) :
    landscapeTempBound d K = 2 * ((d : ℝ) - 2) * (1 + ((K % 2 : ℕ) : ℝ) / (K : ℝ))⁻¹ := by
  rw [landscapeTempBound]

/-! ### Logit Gradient Matrix `G = ∇g(M)` and Criticality Scalars `α`, `β` -/

/-- Explicit Euclidean gradient matrix `G = ∇g(M) ∈ ℝ^{K × (K * n)}` of `logitObjective K n`. -/
def logitGradMatrix (K n : ℕ) (M : Matrix (Fin K) (Fin (K * n)) ℝ) :
    Matrix (Fin K) (Fin (K * n)) ℝ :=
  Matrix.of fun ℓ idx ↦
    ((K * n : ℕ) : ℝ)⁻¹ *
      (Finset.univ.softmax (Matrix.frameCol M idx) ℓ - if ℓ = sampleClass idx then 1 else 0)

theorem logitGradMatrix_def (K n : ℕ) (M : Matrix (Fin K) (Fin (K * n)) ℝ) :
    logitGradMatrix K n M =
      Matrix.of fun ℓ idx ↦
        ((K * n : ℕ) : ℝ)⁻¹ *
          (Finset.univ.softmax (Matrix.frameCol M idx) ℓ -
            if ℓ = sampleClass idx then 1 else 0) := by
  rw [logitGradMatrix]

@[simp]
theorem logitGradMatrix_apply (K n : ℕ) (M : Matrix (Fin K) (Fin (K * n)) ℝ)
    (ℓ : Fin K) (idx : Fin (K * n)) :
    logitGradMatrix K n M ℓ idx =
      ((K * n : ℕ) : ℝ)⁻¹ *
        (Finset.univ.softmax (Matrix.frameCol M idx) ℓ -
          if ℓ = sampleClass idx then 1 else 0) := by
  simp [logitGradMatrix]

/-- Classifier radial multiplier `α_k = ⟨w_k, H g^k⟩ = (Wᵀ H Gᵀ)_{k,k}`. -/
def alphaVec {d K n : ℕ} (τ : ℝ) (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) : Fin K → ℝ :=
  (Wᵀ * H * (logitGradMatrix K n (τ • (Wᵀ * H)))ᵀ).diag

theorem alphaVec_def {d K n : ℕ} (τ : ℝ) (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    alphaVec τ W H = (Wᵀ * H * (logitGradMatrix K n (τ • (Wᵀ * H)))ᵀ).diag := by
  rw [alphaVec]

/-- Feature radial multiplier `β_i = ⟨h_i, W g_i⟩ = (Hᵀ W G)_{i,i}`. -/
def betaVec {d K n : ℕ} (τ : ℝ) (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) : Fin (K * n) → ℝ :=
  (Hᵀ * W * logitGradMatrix K n (τ • (Wᵀ * H))).diag

theorem betaVec_def {d K n : ℕ} (τ : ℝ) (W : Matrix (Fin d) (Fin K) ℝ)
    (H : Matrix (Fin d) (Fin (K * n)) ℝ) :
    betaVec τ W H = (Hᵀ * W * logitGradMatrix K n (τ • (Wᵀ * H))).diag := by
  rw [betaVec]

end Papers.arxiv_2209_09211

end
