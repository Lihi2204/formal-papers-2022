module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Wu, Seungnyun Kim, Byonghyo Shim,
   "Energy-Efficient Power Control and Beamforming for Reconfigurable Intelligent Surface-Aided
   Uplink IoT Networks", arXiv:2203.09090 (v1), https://arxiv.org/abs/2203.09090. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Complex Circle, Complex Oblique, and Product Riemannian Manifolds

Formalizes Section III-A and Section III-B (Eqs. (13)–(14), (22)–(25), Lemmas 1–2) of
Wu–Kim–Shim (`arXiv:2203.09090v1`), together with product inner-product geometry and compactness
of the constraint manifolds (tangent projections and retractions live in `ManifoldOperators.lean`):

1. **Canonical manifold models, inner products, and compactness**:
   - Real inner products `phaseInner` ($g_{\boldsymbol{\theta}}(z_1, z_2) = \Re(z_1^H z_2)$),
     `beamInner` ($g_{\mathbf{W}}(Z_1, Z_2) = \Re\,\mathrm{tr}(Z_1^H Z_2)$, coinciding with the real
     part of the Frobenius inner product in `TauCeti.Analysis.Matrix.Frobenius`), and
     `prodInner = g_θ + g_W`, together with induced norms `prodNormSq` and `prodNorm`,
     Cauchy–Schwarz (`abs_prodInner_le_prodNorm_mul`), and triangle inequality (`prodNorm_add_le`).
   - Complex circle manifold `ComplexCircleManifold N` ($\mathcal{M}_{\boldsymbol{\theta}}$,
     canonically equivalent to `(Fin N → Circle)` and embedded in `(Fin N → ℂ)`) and complex
     oblique manifold `ComplexObliqueManifold M K` ($\mathcal{M}_{\mathbf{W}} = \{\mathbf{W} :
     \mathrm{ddiag}(\mathbf{W}^H \mathbf{W}) = \mathbf{I}_K\}$, canonically equivalent to
     `Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin M)) 1`), both proved compact
     (`isCompact_complexCircleManifold`, `isCompact_complexObliqueManifold`).
   - Smooth embedded submanifold theorem: for `M ≥ 1`, `ComplexCircleManifold N`,
     `ComplexObliqueManifold M K` (via `ComplexObliqueVec M K` in `Fin M → Fin K → ℂ`), and
     `ComplexCircleManifold N ×ˢ ComplexObliqueVec M K` are genuine smooth embedded real
     submanifolds (`Manifold.IsEmbeddedSubmanifold`), with product tangent-subspace decomposition
     (Lemma 1, Eq. (13)), connected to `TauCeti.Manifold.tangentSpaceProdEquiv` and
     `TauCeti.Manifold.inner_tangentSpace_prod`.
2. **Tangent spaces (Lemma 2, Eq. (25))**:
   - Explicit tangent spaces `circleTangentSet θ` (Eq. (25a)), `obliqueTangentSet W`
     (Eq. (25b)), and `prodTangentSet θ W`, proved to be closed real linear subspaces equal to
     `Manifold.submanifoldTangentSubspace`.

## Main declarations

- `phaseInner`, `beamInner`, `prodInner`, `prodNormSq`, `prodNorm`,
  `abs_prodInner_le_prodNorm_mul`, `prodNorm_add_le`.
- `ComplexCircleManifold`, `ComplexObliqueManifold`, `ComplexObliqueVec`, `ddiag`,
  `mem_complexCircleManifold_iff`, `mem_complexObliqueManifold_iff`,
  `isCompact_complexCircleManifold`, `isCompact_complexObliqueManifold`.
- `circleTangentSet`, `obliqueTangentSet`, `prodTangentSet`, `isEmbeddedSubmanifold_circle`,
  `isEmbeddedSubmanifold_oblique`, `isEmbeddedSubmanifold_productBeam`,
  `submanifoldTangentSubspace_circle_eq`, `submanifoldTangentSubspace_oblique_eq`,
  `submanifoldTangentSubspace_productBeam_eq`, `tauCeti_prod_tangent_inner_eq`.

## Source correspondence

- `bare_jrnl.tex`: Section III-A (Lemma 1 Eq. (13)–(14)), Section III-B (Eqs. (22)–(25),
  Lemma 2).
-/

@[expose] public section

namespace Papers.arxiv_2203_09090

open Complex Finset Matrix Metric
open scoped Bundle ComplexConjugate Manifold Matrix Matrix.Norms.Frobenius
  RealInnerProductSpace TauCeti

noncomputable section

/-! ### 1. Matrix Diagonals, Real Inner Products, and Product Manifolds -/

section InnerProductsAndSets

/-- Diagonal matrix `ddiag(X)` extracting the diagonal entries of a square matrix `X`
(Notations, `bare_jrnl.tex:152`). -/
def ddiag {K : Type*} [DecidableEq K] {α : Type*} [Zero α] (X : Matrix K K α) : Matrix K K α :=
  Matrix.diagonal (Matrix.diag X)

/-- Definition of `ddiag`. -/
theorem ddiag_def {K : Type*} [DecidableEq K] {α : Type*} [Zero α] (X : Matrix K K α) :
    ddiag X = Matrix.diagonal (Matrix.diag X) := rfl

@[simp]
theorem ddiag_apply_eq {K : Type*} [DecidableEq K] {α : Type*} [Zero α]
    (X : Matrix K K α) (k : K) : ddiag X k k = X k k := by
  simp [ddiag]

@[simp]
theorem ddiag_apply_ne {K : Type*} [DecidableEq K] {α : Type*} [Zero α]
    (X : Matrix K K α) {j k : K} (h : j ≠ k) : ddiag X j k = 0 := by
  simp [ddiag, Matrix.diagonal_apply_ne _ h]

/-- Real inner product on `Fin N → ℂ` (Eq. (22)–(24)): `g_θ(z₁, z₂) = Re(z₁ᴴ z₂)`. -/
def phaseInner {N : ℕ} (z₁ z₂ : Fin N → ℂ) : ℝ :=
  ∑ n : Fin N, (starRingEnd ℂ (z₁ n) * z₂ n).re

/-- Definition of `phaseInner`. -/
theorem phaseInner_def {N : ℕ} (z₁ z₂ : Fin N → ℂ) :
    phaseInner z₁ z₂ = ∑ n : Fin N, (starRingEnd ℂ (z₁ n) * z₂ n).re := rfl

/-- Real Frobenius inner product on `Matrix (Fin M) (Fin K) ℂ` (Eq. (23)–(24)):
`g_W(Z₁, Z₂) = Re tr(Z₁ᴴ Z₂) = Re ⟪Z₁, Z₂⟫_ℂ`. -/
def beamInner {M K : ℕ} (Z₁ Z₂ : Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  ((Z₁ᴴ * Z₂).trace).re

/-- Definition of `beamInner`. -/
theorem beamInner_def {M K : ℕ} (Z₁ Z₂ : Matrix (Fin M) (Fin K) ℂ) :
    beamInner Z₁ Z₂ = ((Z₁ᴴ * Z₂).trace).re := rfl

/-- `beamInner` agrees with the real part of TauCeti's Frobenius inner product on matrices. -/
theorem beamInner_eq_re_frobenius {M K : ℕ} (Z₁ Z₂ : Matrix (Fin M) (Fin K) ℂ) :
    beamInner Z₁ Z₂ = (inner ℂ Z₁ Z₂).re := by
  rw [beamInner_def, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

/-- Entrywise expansion of `beamInner`. -/
theorem beamInner_eq_sum {M K : ℕ} (Z₁ Z₂ : Matrix (Fin M) (Fin K) ℂ) :
    beamInner Z₁ Z₂ = ∑ m : Fin M, ∑ k : Fin K, (starRingEnd ℂ (Z₁ m k) * Z₂ m k).re := by
  rw [beamInner_eq_re_frobenius, Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Complex.re_sum]

/-- Product inner product `g_Σ = g_θ + g_W` on `(Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ`
(Section III-A & Eq. (24)). -/
def prodInner {N M K : ℕ}
    (u₁ u₂ : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  phaseInner u₁.1 u₂.1 + beamInner u₁.2 u₂.2

/-- Symmetry of `phaseInner`. -/
theorem phaseInner_comm {N : ℕ} (z₁ z₂ : Fin N → ℂ) :
    phaseInner z₁ z₂ = phaseInner z₂ z₁ := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.conj_re (starRingEnd ℂ (z₂ n) * z₁ n), map_mul, RingHomCompTriple.comp_apply]
  simp [mul_comm]

/-- Symmetry of `beamInner`. -/
theorem beamInner_comm {M K : ℕ} (Z₁ Z₂ : Matrix (Fin M) (Fin K) ℂ) :
    beamInner Z₁ Z₂ = beamInner Z₂ Z₁ := by
  rw [beamInner_eq_re_frobenius, beamInner_eq_re_frobenius, ← inner_conj_symm Z₂ Z₁,
    Complex.conj_re]

/-- `phaseInner z z` equals `∑ n, Complex.normSq (z n)`. -/
theorem phaseInner_self {N : ℕ} (z : Fin N → ℂ) :
    phaseInner z z = ∑ n : Fin N, Complex.normSq (z n) := by
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]

/-- `beamInner Z Z` equals the squared Frobenius norm `‖Z‖ ^ 2`. -/
theorem beamInner_self {M K : ℕ} (Z : Matrix (Fin M) (Fin K) ℂ) :
    beamInner Z Z = ‖Z‖ ^ 2 := by
  rw [beamInner_eq_sum, Matrix.frobenius_norm_sq_eq_sum_normSq]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]

/-- Block-diagonal embedding `Σ = blkdiag(θ, W)` combining `θ ∈ ℂ^N` and `W ∈ ℂ^{M × K}`
as a `(N + M) × (1 + K)` matrix (text before Eq. (24)). -/
def sigmaBlkDiag {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    Matrix (Fin N ⊕ Fin M) (Unit ⊕ Fin K) ℂ :=
  Matrix.fromBlocks (Matrix.of fun n (_ : Unit) ↦ θ n) 0 0 W

/-- Real Frobenius inner product of `sigmaBlkDiag` matrices equals `prodInner`. -/
theorem re_frobenius_sigmaBlkDiag {N M K : ℕ}
    (θ₁ θ₂ : Fin N → ℂ) (W₁ W₂ : Matrix (Fin M) (Fin K) ℂ) :
    (inner ℂ (sigmaBlkDiag θ₁ W₁) (sigmaBlkDiag θ₂ W₂)).re = prodInner (θ₁, W₁) (θ₂, W₂) := by
  rw [Matrix.frobenius_inner_eq_sum_conj_mul, Fintype.sum_sum_type, Complex.add_re]
  have h1 : (∑ n : Fin N, ∑ j : Unit ⊕ Fin K,
      starRingEnd ℂ (sigmaBlkDiag θ₁ W₁ (Sum.inl n) j) *
        sigmaBlkDiag θ₂ W₂ (Sum.inl n) j).re = phaseInner θ₁ θ₂ := by
    simp [sigmaBlkDiag, Fintype.sum_sum_type, phaseInner, Complex.re_sum]
  have h2 : (∑ m : Fin M, ∑ j : Unit ⊕ Fin K,
      starRingEnd ℂ (sigmaBlkDiag θ₁ W₁ (Sum.inr m) j) *
        sigmaBlkDiag θ₂ W₂ (Sum.inr m) j).re = beamInner W₁ W₂ := by
    simp [sigmaBlkDiag, Fintype.sum_sum_type, beamInner_eq_sum, Complex.re_sum]
  rw [h1, h2, prodInner]

/-- Complex circle manifold `M_θ = {θ : Fin N → ℂ | ∀ n, ‖θ n‖ = 1}` (Eq. (22)). -/
def ComplexCircleManifold (N : ℕ) : Set (Fin N → ℂ) :=
  {θ | ∀ n : Fin N, ‖θ n‖ = 1}

/-- Complex oblique manifold `M_W = {W ∈ ℂ^{M × K} | ddiag(Wᴴ W) = I_K}` (Eq. (23)). -/
def ComplexObliqueManifold (M K : ℕ) : Set (Matrix (Fin M) (Fin K) ℂ) :=
  {W | ddiag (Wᴴ * W) = 1}

/-- Curried `(Fin M → Fin K → ℂ)` view of `ComplexObliqueManifold M K` carrying the standard
normed/manifold instance `𝓘(ℝ, Fin M → Fin K → ℂ)`. -/
def ComplexObliqueVec (M K : ℕ) : Set (Fin M → Fin K → ℂ) :=
  {W | Matrix.of W ∈ ComplexObliqueManifold M K}

/-- Columnwise unit-norm characterization of `ComplexObliqueManifold`:
`∀ k, ∑ m, normSq (W m k) = 1`. -/
theorem mem_complexObliqueManifold_iff {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) :
    W ∈ ComplexObliqueManifold M K ↔ ∀ k : Fin K, ∑ m : Fin M, Complex.normSq (W m k) = 1 := by
  simp only [ComplexObliqueManifold, Set.mem_ofPred_eq, ddiag]
  constructor
  · intro h k
    have hkk := congrFun (congrFun h k) k
    simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
    have hsum : (∑ m : Fin M, starRingEnd ℂ (W m k) * W m k).re =
        ∑ m : Fin M, Complex.normSq (W m k) := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.normSq_eq_norm_sq]
    have h1 := congrArg Complex.re hkk
    simpa [hsum] using h1
  · intro h
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply_eq]
      have hsum : ∑ m : Fin M, star (W m i) * W m i =
          ((∑ m : Fin M, Complex.normSq (W m i) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
      rw [hsum, h i, Complex.ofReal_one]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

/-- Canonical identification of `ComplexCircleManifold N` with `Fin N → Circle`. -/
def complexCircleEquivPiCircle (N : ℕ) :
    ComplexCircleManifold N ≃ (Fin N → Circle) where
  toFun θ n := ⟨θ.1 n, mem_sphere_zero_iff_norm.mpr (θ.2 n)⟩
  invFun c := ⟨fun n ↦ (c n : ℂ), fun n ↦ Circle.norm_coe (c n)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ ↦ Circle.ext rfl

/-- Canonical identification of `ComplexObliqueManifold M K` with `Fin K → sphere (0 : E) 1`
where `E = EuclideanSpace ℂ (Fin M)`. -/
def complexObliqueEquivPiSphere (M K : ℕ) :
    ComplexObliqueManifold M K ≃ (Fin K → sphere (0 : EuclideanSpace ℂ (Fin M)) 1) where
  toFun W k := ⟨WithLp.toLp 2 (fun m ↦ W.1 m k), by
    rw [mem_sphere_zero_iff_norm]
    have hW := (mem_complexObliqueManifold_iff W.1).mp W.2 k
    have hsq : ‖WithLp.toLp 2 (fun m ↦ W.1 m k)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simpa only [Complex.normSq_eq_norm_sq] using hW
    exact (sq_eq_one_iff.mp hsq).resolve_right
      (by linarith [norm_nonneg (WithLp.toLp 2 (fun m ↦ W.1 m k))])⟩
  invFun c := ⟨Matrix.of fun m k ↦ (c k : EuclideanSpace ℂ (Fin M)) m,
    (mem_complexObliqueManifold_iff _).mpr fun k ↦ by
      have hc : ‖(c k : EuclideanSpace ℂ (Fin M))‖ = 1 := mem_sphere_zero_iff_norm.mp (c k).2
      have hsq : ‖(c k : EuclideanSpace ℂ (Fin M))‖ ^ 2 = 1 := by rw [hc, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa only [Matrix.of_apply, Complex.normSq_eq_norm_sq] using hsq⟩
  left_inv _ := Subtype.ext <| Matrix.ext fun _ _ ↦ rfl
  right_inv _ := funext fun _ ↦ Subtype.ext <| PiLp.ext fun _ ↦ rfl

/-- Definition of `prodInner`. -/
theorem prodInner_def {N M K : ℕ}
    (u₁ u₂ : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner u₁ u₂ = phaseInner u₁.1 u₂.1 + beamInner u₁.2 u₂.2 := rfl

/-- Membership characterization for `ComplexCircleManifold`. -/
theorem mem_complexCircleManifold_iff {N : ℕ} (θ : Fin N → ℂ) :
    θ ∈ ComplexCircleManifold N ↔ ∀ n : Fin N, ‖θ n‖ = 1 := Iff.rfl

private def toProdEuc {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    EuclideanSpace ℂ (Fin N ⊕ (Fin M × Fin K)) :=
  WithLp.toLp 2 (Sum.elim u.1 (fun p ↦ u.2 p.1 p.2))

private lemma toProdEuc_add {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    toProdEuc (u + v) = toProdEuc u + toProdEuc v := by
  ext (n | ⟨m, k⟩) <;> simp [toProdEuc]

private lemma toProdEuc_sub {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    toProdEuc (u - v) = toProdEuc u - toProdEuc v := by
  ext (n | ⟨m, k⟩) <;> simp [toProdEuc]

private lemma toProdEuc_smul {N M K : ℕ} (c : ℝ)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    toProdEuc (c • u) = c • toProdEuc u := by
  ext (n | ⟨m, k⟩) <;> simp [toProdEuc, PiLp.smul_apply, Complex.real_smul]

private lemma re_inner_toProdEuc {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    (inner ℂ (toProdEuc u) (toProdEuc v)).re = prodInner u v := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Complex.add_re,
    Complex.re_sum, Complex.re_sum]
  simp only [toProdEuc, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply']
  have h1 : ∑ n : Fin N, (starRingEnd ℂ (u.1 n) * v.1 n).re = phaseInner u.1 v.1 := rfl
  have h2 : ∑ m : Fin M, (∑ k : Fin K, starRingEnd ℂ (u.2 m k) * v.2 m k).re =
      beamInner u.2 v.2 := by
    rw [beamInner_eq_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.re_sum]
  rw [h1, h2, prodInner_def]

/-- Squared product norm `‖(z, Z)‖² = g_θ(z, z) + g_W(Z, Z)` on `(Fin N → ℂ) × ℂ^{M × K}`. -/
def prodNormSq {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  prodInner u u

/-- Definition of `prodNormSq`. -/
theorem prodNormSq_def {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNormSq u = prodInner u u := rfl

/-- Product norm `‖(z, Z)‖ = √(prodInner (z, Z) (z, Z))` on `(Fin N → ℂ) × ℂ^{M × K}`. -/
def prodNorm {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : ℝ :=
  Real.sqrt (prodNormSq u)

/-- Definition of `prodNorm`. -/
theorem prodNorm_def {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNorm u = Real.sqrt (prodNormSq u) := rfl

private lemma norm_toProdEuc {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    ‖toProdEuc u‖ = prodNorm u := by
  have hsq : ‖toProdEuc u‖ ^ 2 = prodNormSq u := by
    rw [← Complex.ofReal_inj]
    have h1 : ((‖toProdEuc u‖ ^ 2 : ℝ) : ℂ) = inner ℂ (toProdEuc u) (toProdEuc u) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re] at hre
    rw [hre, re_inner_toProdEuc, prodNormSq_def]
  rw [prodNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `prodNormSq u` expands as `∑ n, ‖u.1 n‖² + ∑ m, ∑ k, ‖u.2 m k‖²`. -/
theorem prodNormSq_eq_sum {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNormSq u = ∑ n : Fin N, Complex.normSq (u.1 n) +
      ∑ m : Fin M, ∑ k : Fin K, Complex.normSq (u.2 m k) := by
  rw [prodNormSq_def, prodInner_def, phaseInner_self, beamInner_self,
    Matrix.frobenius_norm_sq_eq_sum_normSq]

/-- `prodNormSq u` is always nonnegative. -/
theorem prodNormSq_nonneg {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : 0 ≤ prodNormSq u := by
  rw [prodNormSq_eq_sum]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)

/-- `prodNorm u` is always nonnegative. -/
theorem prodNorm_nonneg {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : 0 ≤ prodNorm u :=
  Real.sqrt_nonneg _

/-- `(prodNorm u) ^ 2 = prodNormSq u`. -/
theorem prodNorm_sq {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : prodNorm u ^ 2 = prodNormSq u :=
  Real.sq_sqrt (prodNormSq_nonneg u)

/-- `prodNormSq u = 0 ↔ u = 0`. -/
theorem prodNormSq_eq_zero_iff {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : prodNormSq u = 0 ↔ u = 0 := by
  rw [prodNormSq_eq_sum]
  constructor
  · intro h
    have hs1 : 0 ≤ ∑ n : Fin N, Complex.normSq (u.1 n) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    have hs2 : 0 ≤ ∑ m : Fin M, ∑ k : Fin K, Complex.normSq (u.2 m k) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    have h1 : ∑ n : Fin N, Complex.normSq (u.1 n) = 0 := by linarith
    have h2 : ∑ m : Fin M, ∑ k : Fin K, Complex.normSq (u.2 m k) = 0 := by linarith
    refine Prod.ext (funext fun n ↦ ?_) (Matrix.ext fun m k ↦ ?_)
    · have hn := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _) |>.mp h1 n
        (Finset.mem_univ n)
      exact Complex.normSq_eq_zero.mp hn
    · have hm := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) |>.mp h2 m (Finset.mem_univ m)
      have hk := Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _) |>.mp hm k
        (Finset.mem_univ k)
      exact Complex.normSq_eq_zero.mp hk
  · rintro rfl; simp

/-- `prodNorm u = 0 ↔ u = 0`. -/
theorem prodNorm_eq_zero_iff {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : prodNorm u = 0 ↔ u = 0 := by
  rw [prodNorm_def, Real.sqrt_eq_zero (prodNormSq_nonneg u), prodNormSq_eq_zero_iff]

/-- Symmetry of `prodInner`. -/
theorem prodInner_comm {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : prodInner u v = prodInner v u := by
  rw [prodInner_def, prodInner_def, phaseInner_comm, beamInner_comm]

/-- Left additivity of `prodInner`. -/
theorem prodInner_add_left {N M K : ℕ}
    (u₁ u₂ v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner (u₁ + u₂) v = prodInner u₁ v + prodInner u₂ v := by
  rw [← re_inner_toProdEuc, toProdEuc_add, inner_add_left, Complex.add_re, re_inner_toProdEuc,
    re_inner_toProdEuc]

/-- Right additivity of `prodInner`. -/
theorem prodInner_add_right {N M K : ℕ}
    (u v₁ v₂ : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner u (v₁ + v₂) = prodInner u v₁ + prodInner u v₂ := by
  rw [prodInner_comm, prodInner_add_left, prodInner_comm u v₁, prodInner_comm u v₂]

/-- Left subtraction of `prodInner`. -/
theorem prodInner_sub_left {N M K : ℕ}
    (u₁ u₂ v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner (u₁ - u₂) v = prodInner u₁ v - prodInner u₂ v := by
  rw [← re_inner_toProdEuc, toProdEuc_sub, inner_sub_left, Complex.sub_re, re_inner_toProdEuc,
    re_inner_toProdEuc]

/-- Right subtraction of `prodInner`. -/
theorem prodInner_sub_right {N M K : ℕ}
    (u v₁ v₂ : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner u (v₁ - v₂) = prodInner u v₁ - prodInner u v₂ := by
  rw [prodInner_comm, prodInner_sub_left, prodInner_comm u v₁, prodInner_comm u v₂]

/-- Left real scaling of `prodInner`. -/
theorem prodInner_smul_left {N M K : ℕ} (c : ℝ)
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner (c • u) v = c * prodInner u v := by
  have hsmul : c • toProdEuc u = (c : ℂ) • toProdEuc u := by
    ext i
    simp [PiLp.smul_apply, Complex.real_smul]
  rw [← re_inner_toProdEuc, toProdEuc_smul, hsmul, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, re_inner_toProdEuc]

/-- Right real scaling of `prodInner`. -/
theorem prodInner_smul_right {N M K : ℕ} (c : ℝ)
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner u (c • v) = c * prodInner u v := by
  rw [prodInner_comm, prodInner_smul_left, prodInner_comm]

/-- Left negation of `prodInner`. -/
theorem prodInner_neg_left {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner (-u) v = -prodInner u v := by
  simpa using prodInner_smul_left (-1 : ℝ) u v

/-- Right negation of `prodInner`. -/
theorem prodInner_neg_right {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodInner u (-v) = -prodInner u v := by
  simpa using prodInner_smul_right (-1 : ℝ) u v

/-- Expansion `prodNormSq (u + v) = prodNormSq u + 2 * prodInner u v + prodNormSq v`. -/
theorem prodNormSq_add {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNormSq (u + v) = prodNormSq u + 2 * prodInner u v + prodNormSq v := by
  simp only [prodNormSq_def, prodInner_add_left, prodInner_add_right, prodInner_comm v u]
  ring

/-- Expansion `prodNormSq (u - v) = prodNormSq u - 2 * prodInner u v + prodNormSq v`. -/
theorem prodNormSq_sub {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNormSq (u - v) = prodNormSq u - 2 * prodInner u v + prodNormSq v := by
  simp only [prodNormSq_def, prodInner_sub_left, prodInner_sub_right, prodInner_comm v u]
  ring

/-- `prodNorm (c • u) = |c| * prodNorm u` for real `c`. -/
theorem prodNorm_smul {N M K : ℕ} (c : ℝ)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNorm (c • u) = |c| * prodNorm u := by
  rw [← norm_toProdEuc, ← norm_toProdEuc u, toProdEuc_smul, norm_smul, Real.norm_eq_abs]

/-- `prodNormSq (c • u) = c ^ 2 * prodNormSq u` for real `c`. -/
theorem prodNormSq_smul {N M K : ℕ} (c : ℝ)
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNormSq (c • u) = c ^ 2 * prodNormSq u := by
  rw [← prodNorm_sq, prodNorm_smul, mul_pow, sq_abs, prodNorm_sq]

/-- `prodNorm (-u) = prodNorm u`. -/
theorem prodNorm_neg {N M K : ℕ}
    (u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) : prodNorm (-u) = prodNorm u := by
  simpa using prodNorm_smul (-1 : ℝ) u

/-- Cauchy–Schwarz inequality for `prodInner`: `|prodInner u v| ≤ prodNorm u * prodNorm v`. -/
theorem abs_prodInner_le_prodNorm_mul {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    |prodInner u v| ≤ prodNorm u * prodNorm v := by
  rw [← re_inner_toProdEuc, ← norm_toProdEuc u, ← norm_toProdEuc v]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (toProdEuc u) (toProdEuc v))

/-- Triangle inequality for `prodNorm`. -/
theorem prodNorm_add_le {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNorm (u + v) ≤ prodNorm u + prodNorm v := by
  rw [← norm_toProdEuc, ← norm_toProdEuc u, ← norm_toProdEuc v, toProdEuc_add]
  exact norm_add_le (toProdEuc u) (toProdEuc v)

/-- Triangle inequality for `prodNorm` on differences. -/
theorem prodNorm_sub_le {N M K : ℕ}
    (u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    prodNorm (u - v) ≤ prodNorm u + prodNorm v := by
  rw [sub_eq_add_neg]
  exact (prodNorm_add_le u (-v)).trans_eq (by rw [prodNorm_neg])

/-- Compactness of `ComplexCircleManifold N` (product of unit circles in `ℂ`). -/
theorem isCompact_complexCircleManifold (N : ℕ) : IsCompact (ComplexCircleManifold N) := by
  have heq : ComplexCircleManifold N =
      Set.pi Set.univ (fun _ : Fin N ↦ Metric.sphere (0 : ℂ) 1) := by
    ext θ
    simp [ComplexCircleManifold]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere 0 1

/-- Compactness of `ComplexObliqueManifold M K` (continuous image of `Fin K → Sphere`). -/
theorem isCompact_complexObliqueManifold (M K : ℕ) : IsCompact (ComplexObliqueManifold M K) := by
  let g : (Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin M)) 1) →
      Matrix (Fin M) (Fin K) ℂ :=
    fun f ↦ Matrix.of fun m k ↦ (f k).1 m
  have heval (m : Fin M) : Continuous (fun x : EuclideanSpace ℂ (Fin M) ↦ x m) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have hsq : ‖y m - x m‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum
        (fun (j : Fin M) _ ↦ sq_nonneg ‖(y - x) j‖) (Finset.mem_univ m)
    exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans_lt hy
  have hg_cont : Continuous g := by
    have hg0 : Continuous (fun (f : Fin K → Metric.sphere (0 : EuclideanSpace ℂ (Fin M)) 1)
        (m : Fin M) (k : Fin K) ↦ ((f k).1 : EuclideanSpace ℂ (Fin M)) m) :=
      continuous_pi fun m ↦ continuous_pi fun k ↦
        (heval m).comp (continuous_subtype_val.comp (continuous_apply k))
    exact hg0
  have hg_range : Set.range g = ComplexObliqueManifold M K := by
    ext W
    constructor
    · rintro ⟨f, rfl⟩
      exact ((complexObliqueEquivPiSphere M K).symm f).2
    · intro hW
      refine ⟨complexObliqueEquivPiSphere M K ⟨W, hW⟩, ?_⟩
      ext m k
      rfl
  rw [← hg_range]
  exact isCompact_range hg_cont

end InnerProductsAndSets

/-! ### 2. Tangent Spaces and Smooth Embedded Submanifolds (Lemmas 1–2, Eqs. (13), (25)) -/

section TangentAndSubmanifold

/-- Ambient tangent space to `ComplexCircleManifold N` at `θ` (Eq. (25a)):
`T_θ M_θ = {z : Fin N → ℂ | ∀ n, (star (z n) * θ n).re = 0}`. -/
def circleTangentSet {N : ℕ} (θ : Fin N → ℂ) : Set (Fin N → ℂ) :=
  {z | ∀ n : Fin N, (starRingEnd ℂ (z n) * θ n).re = 0}

/-- Equivalence `Re(z^* ⊙ θ) = 0 ↔ Re(θ^* ⊙ z) = 0`. -/
theorem circleTangentSet_iff {N : ℕ} (θ z : Fin N → ℂ) :
    z ∈ circleTangentSet θ ↔ ∀ n : Fin N, (starRingEnd ℂ (θ n) * z n).re = 0 := by
  refine forall_congr' fun n ↦ ?_
  rw [← Complex.conj_re (starRingEnd ℂ (z n) * θ n), map_mul, RingHomCompTriple.comp_apply]
  simp [mul_comm]

/-- Ambient tangent space to `ComplexObliqueManifold M K` at `W` (Eq. (25b)):
`T_W M_W = {Z ∈ ℂ^{M × K} | ddiag(Re(Wᴴ Z)) = 0}`. -/
def obliqueTangentSet {M K : ℕ} (W : Matrix (Fin M) (Fin K) ℂ) :
    Set (Matrix (Fin M) (Fin K) ℂ) :=
  {Z | ddiag ((Wᴴ * Z).map Complex.re) = 0}

/-- Curried `(Fin M → Fin K → ℂ)` view of `obliqueTangentSet`. -/
def obliqueTangentVecSet {M K : ℕ} (W : Fin M → Fin K → ℂ) : Set (Fin M → Fin K → ℂ) :=
  {Z | Matrix.of Z ∈ obliqueTangentSet (Matrix.of W)}

/-- Entrywise characterization of `obliqueTangentSet`: each column of `Z` is real-orthogonal to the
corresponding column of `W`. -/
theorem mem_obliqueTangentSet_iff {M K : ℕ} (W Z : Matrix (Fin M) (Fin K) ℂ) :
    Z ∈ obliqueTangentSet W ↔
      ∀ k : Fin K, ∑ m : Fin M, (starRingEnd ℂ (W m k) * Z m k).re = 0 := by
  simp only [obliqueTangentSet, Set.mem_ofPred_eq, ddiag]
  constructor
  · intro h k
    have hkk := congrFun (congrFun h k) k
    simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.map_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.zero_apply, Complex.re_sum] at hkk
    exact hkk
  · intro h
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp only [Matrix.diagonal_apply_eq, Matrix.diag_apply, Matrix.map_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.zero_apply, Complex.re_sum]
      exact h j
    · simp [Matrix.diagonal_apply_ne _ hjk]

/-- Product tangent space `T_θ M_θ × T_W M_W` (Lemma 1 Eq. (13) & Lemma 2 Eq. (25)). -/
def prodTangentSet {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    Set ((Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :=
  circleTangentSet θ ×ˢ obliqueTangentSet W

/-- Membership characterization for `prodTangentSet`. -/
theorem mem_prodTangentSet_iff {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ)
    (v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) :
    v ∈ prodTangentSet θ W ↔ v.1 ∈ circleTangentSet θ ∧ v.2 ∈ obliqueTangentSet W := Iff.rfl

/-- `prodTangentSet` contains `0`. -/
theorem zero_mem_prodTangentSet {N M K : ℕ} (θ : Fin N → ℂ) (W : Matrix (Fin M) (Fin K) ℂ) :
    (0 : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ) ∈ prodTangentSet θ W := by
  refine ⟨fun n ↦ ?_, (mem_obliqueTangentSet_iff _ _).mpr fun k ↦ ?_⟩
  · simp
  · simp

/-- `prodTangentSet` is closed under addition. -/
theorem add_mem_prodTangentSet {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    {u v : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ}
    (hu : u ∈ prodTangentSet θ W) (hv : v ∈ prodTangentSet θ W) :
    u + v ∈ prodTangentSet θ W := by
  refine ⟨fun n ↦ ?_, (mem_obliqueTangentSet_iff _ _).mpr fun k ↦ ?_⟩
  · have h1 := hu.1 n
    have h2 := hv.1 n
    rw [Prod.fst_add, Pi.add_apply, map_add, add_mul, Complex.add_re, h1, h2, add_zero]
  · have h1 := (mem_obliqueTangentSet_iff W u.2).mp hu.2 k
    have h2 := (mem_obliqueTangentSet_iff W v.2).mp hv.2 k
    rw [Prod.snd_add]
    simp_rw [Matrix.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
    rw [h1, h2, add_zero]

/-- `prodTangentSet` is closed under real scalar multiplication. -/
theorem smul_mem_prodTangentSet {N M K : ℕ} {θ : Fin N → ℂ} {W : Matrix (Fin M) (Fin K) ℂ}
    (c : ℝ) {u : (Fin N → ℂ) × Matrix (Fin M) (Fin K) ℂ} (hu : u ∈ prodTangentSet θ W) :
    c • u ∈ prodTangentSet θ W := by
  refine ⟨fun n ↦ ?_, (mem_obliqueTangentSet_iff _ _).mpr fun k ↦ ?_⟩
  · have h1 := hu.1 n
    change ((starRingEnd ℂ) ((c • u.1) n) * θ n).re = 0
    rw [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc,
      Complex.re_ofReal_mul, h1, mul_zero]
  · have h1 := (mem_obliqueTangentSet_iff W u.2).mp hu.2 k
    change ∑ m : Fin M, ((starRingEnd ℂ) (W m k) * (c • u.2) m k).re = 0
    simp_rw [Matrix.smul_apply, Complex.real_smul,
      show ∀ x y : ℂ, x * ((c : ℂ) * y) = (c : ℂ) * (x * y) from fun x y ↦ by ring,
      Complex.re_ofReal_mul, ← Finset.mul_sum]
    rw [h1, mul_zero]

private lemma hasFDerivAt_complex_normSq_sub_one (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ Complex.normSq w - 1) ((2 : ℝ) • innerSL ℝ z) z := by
  have h1 : HasFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
    have hs := (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    rwa [show ((2 : ℕ) • innerSL ℝ z : ℂ →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ z by
      ext v; simp [nsmul_eq_mul]; ring] at hs
  have hfn : (fun w : ℂ ↦ ‖w‖ ^ 2 - 1) = (fun w : ℂ ↦ Complex.normSq w - 1) := funext fun w ↦ by
    rw [Complex.normSq_eq_norm_sq]
  rw [← hfn]
  exact h1.sub_const 1

/-- **Embedded submanifold theorem for `ComplexCircleManifold N`**: as a regular fiber of the smooth
submersion `θ ↦ (fun n ↦ Complex.normSq (θ n) - 1)` in `(Fin N → ℂ)`, `ComplexCircleManifold N`
is a `C^∞` embedded submanifold of real dimension `N` (`2 * N - N = N`) whose intrinsic tangent
subspace `Manifold.submanifoldTangentSubspace` equals `circleTangentSet θ`. -/
theorem isEmbeddedSubmanifold_circle (N : ℕ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin N → ℂ) ⊤ N (ComplexCircleManifold N) := by
  let g : (Fin N → ℂ) → (Fin N → ℝ) := fun θ n ↦ Complex.normSq (θ n) - 1
  have hpre : ComplexCircleManifold N = g ⁻¹' {(0 : Fin N → ℝ)} := by
    ext θ
    simp only [ComplexCircleManifold, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, funext_iff, Pi.zero_apply, sub_eq_zero, g,
      Complex.normSq_eq_norm_sq, sq_eq_one_iff]
    refine forall_congr' fun n ↦ ⟨fun h ↦ Or.inl h, fun h ↦ ?_⟩
    rcases h with h | h
    · exact h
    · exfalso; linarith [norm_nonneg (θ n)]
  have hg_smooth : ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℝ) ⊤ g := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_pi.mpr fun n ↦ ?_
    have hcomp : (fun θ : Fin N → ℂ ↦ Complex.normSq (θ n) - 1) =
        (fun z : ℂ ↦ z.re * z.re + z.im * z.im - 1) ∘
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n) := funext fun θ ↦ by
      simp [Complex.normSq_apply]
    rw [hcomp]
    exact (((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).sub contDiff_const).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n).contDiff
  have hg_fderiv (θ : Fin N → ℂ) :
      HasMFDerivAt 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℝ) g θ
        (ContinuousLinearMap.pi fun n : Fin N ↦
          ((2 : ℝ) • innerSL ℝ (θ n)).comp
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n)) := by
    refine HasFDerivAt.hasMFDerivAt ?_
    change HasFDerivAt (fun x ↦ fun n ↦ g x n) (ContinuousLinearMap.pi fun n ↦
      ((2 : ℝ) • innerSL ℝ (θ n)).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n)) θ
    rw [hasFDerivAt_pi]
    intro n
    exact (hasFDerivAt_complex_normSq_sub_one (θ n)).comp θ
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n).hasFDerivAt
  have hg_reg : TauCeti.IsRegularValue 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℝ) g 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro θ hθ
    have hθ_norm : ∀ n, ‖θ n‖ = 1 := by
      intro n
      have h0 := congrFun hθ n
      simp only [g, Pi.zero_apply, sub_eq_zero, Complex.normSq_eq_norm_sq, sq_eq_one_iff] at h0
      exact h0.resolve_right (by linarith [norm_nonneg (θ n)])
    rw [TauCeti.isRegularPoint_iff, (hg_fderiv θ).mfderiv]
    intro y
    refine ⟨fun n ↦ (y n / 2 : ℝ) • θ n, funext fun n ↦ ?_⟩
    change (ContinuousLinearMap.pi fun n : Fin N ↦
      ((2 : ℝ) • innerSL ℝ (θ n)).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n))
      (fun n ↦ (y n / 2 : ℝ) • θ n) n = y n
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ_norm n, one_pow, mul_one]
    ring
  have hfin_c : Module.finrank ℝ (Fin N → ℂ) = 2 * N := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    simp [mul_comm]
  have hfin_r : Module.finrank ℝ (Fin N → ℝ) = N := by
    rw [Module.finrank_pi]; simp
  rw [hpre]
  have hdim : Module.finrank ℝ (Fin N → ℝ) ≤ Module.finrank ℝ (Fin N → ℂ) := by omega
  have heq : Module.finrank ℝ (Fin N → ℂ) - Module.finrank ℝ (Fin N → ℝ) = N := by omega
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue (I := 𝓘(ℝ, Fin N → ℂ))
    (J := 𝓘(ℝ, Fin N → ℝ)) le_top hg_smooth
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Fin N → ℝ)) (x := (0 : Fin N → ℝ)))
    hg_reg hdim
  rwa [heq] at hsub

/-- Intrinsic tangent subspace `Manifold.submanifoldTangentSubspace` of `ComplexCircleManifold N`
at `θ ∈ ComplexCircleManifold N` coincides with `circleTangentSet θ` (Lemma 2 Eq. (25a)). -/
theorem submanifoldTangentSubspace_circle_eq {N : ℕ} {θ : Fin N → ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) :
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin N → ℂ) (ComplexCircleManifold N) θ :
        Set (TangentSpace 𝓘(ℝ, Fin N → ℂ) θ)) =
      circleTangentSet θ := by
  let g : (Fin N → ℂ) → (Fin N → ℝ) := fun x n ↦ Complex.normSq (x n) - 1
  have hpre : ComplexCircleManifold N = g ⁻¹' {(0 : Fin N → ℝ)} := by
    ext x
    simp only [ComplexCircleManifold, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_singleton_iff, funext_iff, Pi.zero_apply, sub_eq_zero, g,
      Complex.normSq_eq_norm_sq, sq_eq_one_iff]
    refine forall_congr' fun n ↦ ⟨fun h ↦ Or.inl h, fun h ↦ ?_⟩
    rcases h with h | h
    · exact h
    · exfalso; linarith [norm_nonneg (x n)]
  have hg_smooth : ContMDiff 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℝ) ⊤ g := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_pi.mpr fun n ↦ ?_
    have hcomp : (fun x : Fin N → ℂ ↦ Complex.normSq (x n) - 1) =
        (fun z : ℂ ↦ z.re * z.re + z.im * z.im - 1) ∘
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n) := funext fun x ↦ by
      simp [Complex.normSq_apply]
    rw [hcomp]
    exact (((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).sub contDiff_const).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n).contDiff
  have hg_fderiv (x : Fin N → ℂ) :
      HasMFDerivAt 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℝ) g x
        (ContinuousLinearMap.pi fun n : Fin N ↦
          ((2 : ℝ) • innerSL ℝ (x n)).comp
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n)) := by
    refine HasFDerivAt.hasMFDerivAt ?_
    change HasFDerivAt (fun y ↦ fun n ↦ g y n) (ContinuousLinearMap.pi fun n ↦
      ((2 : ℝ) • innerSL ℝ (x n)).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n)) x
    rw [hasFDerivAt_pi]
    intro n
    exact (hasFDerivAt_complex_normSq_sub_one (x n)).comp x
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n).hasFDerivAt
  have hg_reg : TauCeti.IsRegularValue 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℝ) g 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro x hx
    have hx_norm : ∀ n, ‖x n‖ = 1 := by
      intro n
      have h0 := congrFun hx n
      simp only [g, Pi.zero_apply, sub_eq_zero, Complex.normSq_eq_norm_sq, sq_eq_one_iff] at h0
      exact h0.resolve_right (by linarith [norm_nonneg (x n)])
    rw [TauCeti.isRegularPoint_iff, (hg_fderiv x).mfderiv]
    intro y
    refine ⟨fun n ↦ (y n / 2 : ℝ) • x n, funext fun n ↦ ?_⟩
    change (ContinuousLinearMap.pi fun n : Fin N ↦
      ((2 : ℝ) • innerSL ℝ (x n)).comp
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n))
      (fun n ↦ (y n / 2 : ℝ) • x n) n = y n
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_smul_right, real_inner_self_eq_norm_sq, hx_norm n, one_pow, mul_one]
    ring
  have hθ0 : θ ∈ g ⁻¹' {(0 : Fin N → ℝ)} := by rw [← hpre]; exact hθ
  have hsub := Manifold.submanifoldTangentSubspace_preimage_regularValue (I := 𝓘(ℝ, Fin N → ℂ))
    (J := 𝓘(ℝ, Fin N → ℝ)) le_top hg_smooth
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Fin N → ℝ)) (x := (0 : Fin N → ℝ)))
    hg_reg hθ0
  rw [← hpre] at hsub
  rw [hsub]
  ext z
  let z' : Fin N → ℂ := NormedSpace.fromTangentSpace θ z
  have hz_ker : z ∈ LinearMap.ker (mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℝ) g θ).toLinearMap ↔
      (ContinuousLinearMap.pi fun n : Fin N ↦
        ((2 : ℝ) • innerSL ℝ (θ n)).comp
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℂ) n)) z' =
        (0 : Fin N → ℝ) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, (hg_fderiv θ).mfderiv]
    rfl
  change z ∈ ((LinearMap.ker (mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin N → ℝ) g θ).toLinearMap :
      Submodule ℝ (TangentSpace 𝓘(ℝ, Fin N → ℂ) θ)) : Set (TangentSpace 𝓘(ℝ, Fin N → ℂ) θ)) ↔
    z' ∈ circleTangentSet θ
  rw [SetLike.mem_coe, hz_ker, funext_iff, circleTangentSet_iff]
  refine forall_congr' fun n ↦ ?_
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, Pi.zero_apply]
  rw [Complex.inner, mul_comm (z' n), mul_eq_zero]
  simp

/-- **Embedded submanifold theorem for `ComplexObliqueVec M K`**: when `M ≥ 1`, as the regular
fiber of `W ↦ (fun k ↦ ∑ m, normSq (W m k) - 1)` in `Fin M → Fin K → ℂ`,
`ComplexObliqueVec M K` is a `C^∞` embedded submanifold of real dimension `(2 * M - 1) * K`
whose intrinsic tangent subspace equals `obliqueTangentVecSet W`. -/
theorem isEmbeddedSubmanifold_oblique {M K : ℕ} (hM : 0 < M) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin M → Fin K → ℂ) ⊤ ((2 * M - 1) * K)
      (ComplexObliqueVec M K) := by
  let g : (Fin M → Fin K → ℂ) → (Fin K → ℝ) :=
    fun W k ↦ ∑ m : Fin M, Complex.normSq (W m k) - 1
  have hpre : ComplexObliqueVec M K = g ⁻¹' {(0 : Fin K → ℝ)} := by
    ext W
    simp only [ComplexObliqueVec, Set.mem_ofPred_eq, mem_complexObliqueManifold_iff,
      Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Pi.zero_apply, g, sub_eq_zero]
    rfl
  let entryProj (m : Fin M) (k : Fin K) : (Fin M → Fin K → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin K) (φ := fun _ ↦ ℂ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin M) (φ := fun _ ↦ (Fin K → ℂ)) m)
  have hg_fderiv (W : Fin M → Fin K → ℂ) :
      HasMFDerivAt 𝓘(ℝ, Fin M → Fin K → ℂ) 𝓘(ℝ, Fin K → ℝ) g W
        (ContinuousLinearMap.pi fun k : Fin K ↦
          ∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (W m k)).comp (entryProj m k)) := by
    refine HasFDerivAt.hasMFDerivAt ?_
    change HasFDerivAt (fun x ↦ fun k ↦ g x k) (ContinuousLinearMap.pi fun k : Fin K ↦
      ∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (W m k)).comp (entryProj m k)) W
    rw [hasFDerivAt_pi]
    intro k
    have hsum : HasFDerivAt (fun X : Fin M → Fin K → ℂ ↦
        ∑ m : Fin M, Complex.normSq (X m k))
        (∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (W m k)).comp (entryProj m k)) W :=
      HasFDerivAt.fun_sum fun m _ ↦ by
        have hm : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (W m k)) (W m k) := by
          have hs := (hasStrictFDerivAt_norm_sq (W m k)).hasFDerivAt
          rwa [show ((2 : ℕ) • innerSL ℝ (W m k) : ℂ →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ (W m k) by
            ext v; simp [nsmul_eq_mul]; ring] at hs
        have hm' := hm.comp W (entryProj m k).hasFDerivAt
        have hfn : (fun X : Fin M → Fin K → ℂ ↦ ‖entryProj m k X‖ ^ 2) =
            fun X ↦ Complex.normSq (X m k) := funext fun X ↦ by
          simp [entryProj, Complex.normSq_eq_norm_sq]
        rwa [← hfn]
    simpa [g] using hsum.sub_const 1
  have hg_smooth : ContMDiff 𝓘(ℝ, Fin M → Fin K → ℂ) 𝓘(ℝ, Fin K → ℝ) ⊤ g := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_pi.mpr fun k ↦ ?_
    refine (ContDiff.sum fun m _ ↦ ?_).sub contDiff_const
    have hcomp : (fun W : Fin M → Fin K → ℂ ↦ Complex.normSq (W m k)) =
        (fun z : ℂ ↦ z.re * z.re + z.im * z.im) ∘ entryProj m k := funext fun W ↦ by
      simp [entryProj, Complex.normSq_apply]
    rw [hcomp]
    exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).comp (entryProj m k).contDiff
  have hg_reg :
      TauCeti.IsRegularValue 𝓘(ℝ, Fin M → Fin K → ℂ) 𝓘(ℝ, Fin K → ℝ) g 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro W hW
    have hW_col : ∀ k, ∑ m : Fin M, Complex.normSq (W m k) = 1 := by
      intro k
      have h0 := congrFun hW k
      simpa [g, sub_eq_zero] using h0
    rw [TauCeti.isRegularPoint_iff, (hg_fderiv W).mfderiv]
    intro y
    let V : Fin M → Fin K → ℂ := fun m k ↦ (y k / 2 : ℝ) • W m k
    refine ⟨V, funext fun k ↦ ?_⟩
    change (ContinuousLinearMap.pi fun k : Fin K ↦
        ∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (W m k)).comp (entryProj m k)) V k = y k
    rw [ContinuousLinearMap.pi_apply, sum_apply]
    have hsum : ∑ m : Fin M, (((2 : ℝ) • innerSL ℝ (W m k)).comp (entryProj m k)) V =
        y k * ∑ m : Fin M, Complex.normSq (W m k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        entryProj, ContinuousLinearMap.proj_apply, V, real_inner_smul_right,
        real_inner_self_eq_norm_sq, Complex.normSq_eq_norm_sq]
      ring
    rw [hsum, hW_col k, mul_one]
  have hfin_mat : Module.finrank ℝ (Fin M → Fin K → ℂ) = 2 * M * K := by
    rw [Module.finrank_pi_fintype]
    have hinner : Module.finrank ℝ (Fin K → ℂ) = 2 * K := by
      rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]
      simp [mul_comm]
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  have hfin_r : Module.finrank ℝ (Fin K → ℝ) = K := by
    rw [Module.finrank_pi]; simp
  rw [hpre]
  have hdim : Module.finrank ℝ (Fin K → ℝ) ≤ Module.finrank ℝ (Fin M → Fin K → ℂ) := by
    rw [hfin_mat, hfin_r]
    nlinarith
  have heq : Module.finrank ℝ (Fin M → Fin K → ℂ) - Module.finrank ℝ (Fin K → ℝ) =
      (2 * M - 1) * K := by
    rw [hfin_mat, hfin_r]
    rcases M with _ | M'
    · omega
    · simp only [Nat.mul_sub_right_distrib, one_mul]
  have hsub := Manifold.isEmbeddedSubmanifold_preimage_regularValue
    (I := 𝓘(ℝ, Fin M → Fin K → ℂ)) (J := 𝓘(ℝ, Fin K → ℝ))
    le_top hg_smooth
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Fin K → ℝ)) (x := (0 : Fin K → ℝ)))
    hg_reg hdim
  rwa [heq] at hsub

/-- Intrinsic tangent subspace `Manifold.submanifoldTangentSubspace` of `ComplexObliqueVec M K`
at `W ∈ ComplexObliqueVec M K` coincides with `obliqueTangentVecSet W` (Lemma 2 Eq. (25b)). -/
theorem submanifoldTangentSubspace_oblique_eq {M K : ℕ} {W : Fin M → Fin K → ℂ}
    (hW : W ∈ ComplexObliqueVec M K) :
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin M → Fin K → ℂ)
        (ComplexObliqueVec M K) W : Set (TangentSpace 𝓘(ℝ, Fin M → Fin K → ℂ) W)) =
      obliqueTangentVecSet W := by
  let g : (Fin M → Fin K → ℂ) → (Fin K → ℝ) :=
    fun X k ↦ ∑ m : Fin M, Complex.normSq (X m k) - 1
  have hpre : ComplexObliqueVec M K = g ⁻¹' {(0 : Fin K → ℝ)} := by
    ext X
    simp only [ComplexObliqueVec, Set.mem_ofPred_eq, mem_complexObliqueManifold_iff,
      Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Pi.zero_apply, g, sub_eq_zero]
    rfl
  let entryProj (m : Fin M) (k : Fin K) : (Fin M → Fin K → ℂ) →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin K) (φ := fun _ ↦ ℂ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin M) (φ := fun _ ↦ (Fin K → ℂ)) m)
  have hg_fderiv (X : Fin M → Fin K → ℂ) :
      HasMFDerivAt 𝓘(ℝ, Fin M → Fin K → ℂ) 𝓘(ℝ, Fin K → ℝ) g X
        (ContinuousLinearMap.pi fun k : Fin K ↦
          ∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (X m k)).comp (entryProj m k)) := by
    refine HasFDerivAt.hasMFDerivAt ?_
    change HasFDerivAt (fun y ↦ fun k ↦ g y k) (ContinuousLinearMap.pi fun k : Fin K ↦
      ∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (X m k)).comp (entryProj m k)) X
    rw [hasFDerivAt_pi]
    intro k
    have hsum : HasFDerivAt (fun Y : Fin M → Fin K → ℂ ↦
        ∑ m : Fin M, Complex.normSq (Y m k))
        (∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (X m k)).comp (entryProj m k)) X :=
      HasFDerivAt.fun_sum fun m _ ↦ by
        have hm : HasFDerivAt (fun z : ℂ ↦ ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ (X m k)) (X m k) := by
          have hs := (hasStrictFDerivAt_norm_sq (X m k)).hasFDerivAt
          rwa [show ((2 : ℕ) • innerSL ℝ (X m k) : ℂ →L[ℝ] ℝ) = (2 : ℝ) • innerSL ℝ (X m k) by
            ext v; simp [nsmul_eq_mul]; ring] at hs
        have hm' := hm.comp X (entryProj m k).hasFDerivAt
        have hfn : (fun Y : Fin M → Fin K → ℂ ↦ ‖entryProj m k Y‖ ^ 2) =
            fun Y ↦ Complex.normSq (Y m k) := funext fun Y ↦ by
          simp [entryProj, Complex.normSq_eq_norm_sq]
        rwa [← hfn]
    simpa [g] using hsum.sub_const 1
  have hg_smooth : ContMDiff 𝓘(ℝ, Fin M → Fin K → ℂ) 𝓘(ℝ, Fin K → ℝ) ⊤ g := by
    rw [contMDiff_iff_contDiff]
    refine contDiff_pi.mpr fun k ↦ ?_
    refine (ContDiff.sum fun m _ ↦ ?_).sub contDiff_const
    have hcomp : (fun X : Fin M → Fin K → ℂ ↦ Complex.normSq (X m k)) =
        (fun z : ℂ ↦ z.re * z.re + z.im * z.im) ∘ entryProj m k := funext fun X ↦ by
      simp [entryProj, Complex.normSq_apply]
    rw [hcomp]
    exact ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)).comp (entryProj m k).contDiff
  have hg_reg :
      TauCeti.IsRegularValue 𝓘(ℝ, Fin M → Fin K → ℂ) 𝓘(ℝ, Fin K → ℝ) g 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro X hX
    have hX_col : ∀ k, ∑ m : Fin M, Complex.normSq (X m k) = 1 := by
      intro k
      have h0 := congrFun hX k
      simpa [g, sub_eq_zero] using h0
    rw [TauCeti.isRegularPoint_iff, (hg_fderiv X).mfderiv]
    intro y
    let V : Fin M → Fin K → ℂ := fun m k ↦ (y k / 2 : ℝ) • X m k
    refine ⟨V, funext fun k ↦ ?_⟩
    change (ContinuousLinearMap.pi fun k : Fin K ↦
        ∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (X m k)).comp (entryProj m k)) V k = y k
    rw [ContinuousLinearMap.pi_apply, sum_apply]
    have hsum : ∑ m : Fin M, (((2 : ℝ) • innerSL ℝ (X m k)).comp (entryProj m k)) V =
        y k * ∑ m : Fin M, Complex.normSq (X m k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
        entryProj, ContinuousLinearMap.proj_apply, V, real_inner_smul_right,
        real_inner_self_eq_norm_sq, Complex.normSq_eq_norm_sq]
      ring
    rw [hsum, hX_col k, mul_one]
  have hW0 : W ∈ g ⁻¹' {(0 : Fin K → ℝ)} := by rw [← hpre]; exact hW
  have hsub := Manifold.submanifoldTangentSubspace_preimage_regularValue
    (I := 𝓘(ℝ, Fin M → Fin K → ℂ)) (J := 𝓘(ℝ, Fin K → ℝ))
    le_top hg_smooth
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Fin K → ℝ)) (x := (0 : Fin K → ℝ)))
    hg_reg hW0
  rw [← hpre] at hsub
  rw [hsub]
  ext Z
  let Z' : Fin M → Fin K → ℂ := NormedSpace.fromTangentSpace W Z
  have hZ_ker : Z ∈ LinearMap.ker
        (mfderiv 𝓘(ℝ, Fin M → Fin K → ℂ) 𝓘(ℝ, Fin K → ℝ) g W).toLinearMap ↔
      (ContinuousLinearMap.pi fun k : Fin K ↦
        ∑ m : Fin M, ((2 : ℝ) • innerSL ℝ (W m k)).comp (entryProj m k)) Z' =
        (0 : Fin K → ℝ) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, (hg_fderiv W).mfderiv]
    rfl
  change Z ∈ ((LinearMap.ker (mfderiv 𝓘(ℝ, Fin M → Fin K → ℂ) 𝓘(ℝ, Fin K → ℝ) g W).toLinearMap :
      Submodule ℝ (TangentSpace 𝓘(ℝ, Fin M → Fin K → ℂ) W)) :
      Set (TangentSpace 𝓘(ℝ, Fin M → Fin K → ℂ) W)) ↔
    Z' ∈ obliqueTangentVecSet W
  rw [SetLike.mem_coe, hZ_ker, funext_iff, obliqueTangentVecSet, Set.mem_ofPred_eq,
    mem_obliqueTangentSet_iff]
  refine forall_congr' fun k ↦ ?_
  rw [ContinuousLinearMap.pi_apply, sum_apply, Pi.zero_apply]
  have hsum : ∑ m : Fin M, (((2 : ℝ) • innerSL ℝ (W m k)).comp (entryProj m k)) Z' =
      2 * ∑ m : Fin M, (starRingEnd ℂ (Matrix.of W m k) * Matrix.of Z' m k).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
      entryProj, ContinuousLinearMap.proj_apply]
    rw [Complex.inner, mul_comm (Z' m k)]
    simp
  rw [hsum, mul_eq_zero]
  simp

/-- **Lemma 1 & Lemma 2 product tangent-space decomposition**: the product
`ComplexCircleManifold N ×ˢ ComplexObliqueVec M K` is a `C^∞` embedded submanifold of
dimension `N + (2 * M - 1) * K` (when `M > 0`), and its intrinsic tangent subspace equals
`circleTangentSet θ ×ˢ obliqueTangentVecSet W` (Eq. (13) & Eq. (25)). -/
theorem isEmbeddedSubmanifold_productBeam {N M K : ℕ} (hM : 0 < M) :
    Manifold.IsEmbeddedSubmanifold
      (𝓘(ℝ, Fin N → ℂ).prod 𝓘(ℝ, Fin M → Fin K → ℂ))
      ⊤ (N + (2 * M - 1) * K)
      (ComplexCircleManifold N ×ˢ ComplexObliqueVec M K) :=
  Manifold.isEmbeddedSubmanifold_prod (isEmbeddedSubmanifold_circle N)
    (isEmbeddedSubmanifold_oblique hM)

/-- Intrinsic product tangent space identity (Lemma 1 Eq. (13) and Lemma 2 Eq. (25)). -/
theorem submanifoldTangentSubspace_productBeam_eq {N M K : ℕ} (hM : 0 < M)
    {θ : Fin N → ℂ} {W : Fin M → Fin K → ℂ}
    (hθ : θ ∈ ComplexCircleManifold N) (hW : W ∈ ComplexObliqueVec M K) :
    (Manifold.submanifoldTangentSubspace
        (𝓘(ℝ, Fin N → ℂ).prod 𝓘(ℝ, Fin M → Fin K → ℂ))
        (ComplexCircleManifold N ×ˢ ComplexObliqueVec M K) (θ, W) :
        Set (TangentSpace (𝓘(ℝ, Fin N → ℂ).prod 𝓘(ℝ, Fin M → Fin K → ℂ)) (θ, W))) =
      circleTangentSet θ ×ˢ obliqueTangentVecSet W := by
  have hprod := Manifold.submanifoldTangentSubspace_prod
    (I₁ := 𝓘(ℝ, Fin N → ℂ)) (I₂ := 𝓘(ℝ, Fin M → Fin K → ℂ))
    le_top (isEmbeddedSubmanifold_circle N) (isEmbeddedSubmanifold_oblique hM) hθ hW
  ext p
  have h1 : p.1 ∈ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin N → ℂ)
      (ComplexCircleManifold N) θ : Set (TangentSpace 𝓘(ℝ, Fin N → ℂ) θ)) ↔
      (p.1 : Fin N → ℂ) ∈ circleTangentSet θ :=
    Set.ext_iff.mp (submanifoldTangentSubspace_circle_eq hθ) p.1
  have h2 : p.2 ∈ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin M → Fin K → ℂ)
      (ComplexObliqueVec M K) W : Set (TangentSpace 𝓘(ℝ, Fin M → Fin K → ℂ) W)) ↔
      (p.2 : Fin M → Fin K → ℂ) ∈ obliqueTangentVecSet W :=
    Set.ext_iff.mp (submanifoldTangentSubspace_oblique_eq hW) p.2
  have hp : p ∈ (Manifold.submanifoldTangentSubspace
      (𝓘(ℝ, Fin N → ℂ).prod 𝓘(ℝ, Fin M → Fin K → ℂ))
      (ComplexCircleManifold N ×ˢ ComplexObliqueVec M K) (θ, W) :
      Set (TangentSpace (𝓘(ℝ, Fin N → ℂ).prod 𝓘(ℝ, Fin M → Fin K → ℂ)) (θ, W))) ↔
      p.1 ∈ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin N → ℂ)
        (ComplexCircleManifold N) θ : Set (TangentSpace 𝓘(ℝ, Fin N → ℂ) θ)) ∧
      p.2 ∈ (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Fin M → Fin K → ℂ)
        (ComplexObliqueVec M K) W : Set (TangentSpace 𝓘(ℝ, Fin M → Fin K → ℂ) W)) := by
    have hmem := SetLike.ext_iff.mp hprod p
    exact hmem.trans Submodule.mem_prod
  exact hp.trans (and_congr h1 h2)

/-- TauCeti product Riemannian tangent space bridge: for any Riemannian product `M₁ × M₂`,
TauCeti's product metric decomposes tangent vectors via `TauCeti.Manifold.tangentSpaceProdEquiv`
and sums their factor inner products (Lemma 1 Eq. (13)–(14)). -/
theorem tauCeti_prod_tangent_inner_eq {M₁ M₂ E₁ E₂ H₁ H₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {I₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
    [Bundle.RiemannianBundle (fun x : M₁ ↦ TangentSpace I₁ x)]
    [Bundle.RiemannianBundle (fun y : M₂ ↦ TangentSpace I₂ y)]
    (p : M₁ × M₂) (v w : TangentSpace (I₁.prod I₂) p) :
    inner ℝ v w =
      inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p v).1
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).1 +
        inner ℝ (TauCeti.Manifold.tangentSpaceProdEquiv p v).2
          (TauCeti.Manifold.tangentSpaceProdEquiv p w).2 :=
  TauCeti.Manifold.inner_tangentSpace_prod p v w

end TangentAndSubmanifold

end

end Papers.arxiv_2203_09090
