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

public import Papers.arxiv_2206_10138.ConeConvolution
public import PaperLib.Geometry.Riemannian.PositiveDefiniteMetric

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# Affine-Invariant Riemannian Metric and Thompson Metric on `𝒫_m`

This module formalizes the Riemannian metric `d_R` and Thompson metric `d_T` on the cone of real
`m × m` symmetric positive definite matrices `TauCeti.PosDefMatrix m` from Section 2 of Bagyan and
Richards (`arXiv:2206.10138`), bridging `TauCeti.PosDefMatrix m` to the canonical metric carrier
`Matrix.PosDefMatrix (Fin m)` from `PaperLib.Geometry.Riemannian.PositiveDefiniteMetric`.

## Main declarations

* `Papers.arxiv_2206_10138.riemannianDist`: the affine-invariant Riemannian metric `d_R(A, B)`.
* `Papers.arxiv_2206_10138.riemannianDist_triangle`: triangle inequality.
* `Papers.arxiv_2206_10138.riemannianDist_glAction`: `GL(m, ℝ)`-congruence invariance of `d_R`.
* `Papers.arxiv_2206_10138.riemannianDist_coneConv_left`: left-translation invariance
  `d_R(X ∘ A, X ∘ B) = d_R(A, B)` (first equality of Proposition 2.3).
* `Papers.arxiv_2206_10138.thompsonDist`: the Thompson metric `d_T(A, B)` (Remark 2.4).
* `Papers.arxiv_2206_10138.thompsonDist_le_riemannianDist` and
  `Papers.arxiv_2206_10138.riemannianDist_le_sqrt_mul_thompsonDist`: the two-sided norm
  equivalence `d_T(A, B) ≤ d_R(A, B) ≤ √m * d_T(A, B)` (Remark 2.4).

## Source correspondence

* `main.tex`, Section 2, lines 256–327:
  - Eq. `\label{triangle_ineq}` (line 263), Eq. `\label{Riemannianmetric2}` (line 268);
  - Proposition 2.3 (`\label{prop:invariancemetrics}`, lines 273–314);
  - Remark 2.4 (Thompson metric comparison, lines 316–327).

## Formalization notes

* In Proposition 2.3 (`\label{prop:invariancemetrics}`, lines 273–314), the first distributional
  identity `d_R(X ∘ A, X ∘ B) ≟ d_R(A, B)` holds identically pointwise
  (`riemannianDist_coneConv_left`), whereas the second identity
  `d_R(A ∘ X, B ∘ X) ≟ d_R(A, B)` fails in general for non-commuting matrices
  (documented in `Papers/arxiv_2206_10138/README.md`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2206_10138

variable {m : ℕ}

/-! ### Bridge to `Matrix.PosDefMatrix (Fin m)` and basic metric properties of `d_R` -/

/-- Embed `TauCeti.PosDefMatrix m` into the `PaperLib` Riemannian metric carrier
`Matrix.PosDefMatrix (Fin m)`. -/
@[expose] def toMetricPosDef (A : TauCeti.PosDefMatrix m) : Matrix.PosDefMatrix (Fin m) :=
  ⟨(A : Matrix (Fin m) (Fin m) ℝ), A.2⟩

@[simp]
theorem coe_toMetricPosDef (A : TauCeti.PosDefMatrix m) :
    ((toMetricPosDef A : Matrix.PosDefMatrix (Fin m)) : Matrix (Fin m) (Fin m) ℝ) =
      (A : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

theorem toMetricPosDef_injective :
    Function.Injective (toMetricPosDef : TauCeti.PosDefMatrix m → Matrix.PosDefMatrix (Fin m)) := by
  intro A B h
  apply posDefMatrix_ext
  exact congrArg (fun M : Matrix.PosDefMatrix (Fin m) ↦ (M : Matrix (Fin m) (Fin m) ℝ)) h

theorem continuous_toMetricPosDef :
    Continuous (toMetricPosDef : TauCeti.PosDefMatrix m → Matrix.PosDefMatrix (Fin m)) :=
  Matrix.PosDefMatrix.isEmbedding_coe.continuous_iff.mpr continuous_posDefVal

/-- The affine-invariant Riemannian metric `d_R(A, B)` on `TauCeti.PosDefMatrix m`. -/
def riemannianDist (A B : TauCeti.PosDefMatrix m) : ℝ :=
  dist (toMetricPosDef A) (toMetricPosDef B)

@[simp]
theorem riemannianDist_self (A : TauCeti.PosDefMatrix m) : riemannianDist A A = 0 :=
  dist_self _

theorem riemannianDist_nonneg (A B : TauCeti.PosDefMatrix m) : 0 ≤ riemannianDist A B :=
  dist_nonneg

theorem riemannianDist_comm (A B : TauCeti.PosDefMatrix m) :
    riemannianDist A B = riemannianDist B A :=
  dist_comm _ _

/-- **Triangle inequality** (`\label{triangle_ineq}`, line 263):
`d_R(A, C) ≤ d_R(A, B) + d_R(B, C)`. -/
theorem riemannianDist_triangle (A B C : TauCeti.PosDefMatrix m) :
    riemannianDist A C ≤ riemannianDist A B + riemannianDist B C :=
  dist_triangle _ _ _

theorem riemannianDist_eq_zero_iff (A B : TauCeti.PosDefMatrix m) :
    riemannianDist A B = 0 ↔ A = B := by
  simp only [riemannianDist, dist_eq_zero]
  exact ⟨fun h ↦ toMetricPosDef_injective h, fun h ↦ by rw [h]⟩

/-- Continuity of `riemannianDist` on `TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m`. -/
theorem continuous_riemannianDist :
    Continuous (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      riemannianDist p.1 p.2) :=
  continuous_dist.comp (continuous_toMetricPosDef.prodMap continuous_toMetricPosDef)

/-- Measurability of `riemannianDist`. -/
theorem measurable_riemannianDist :
    Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      riemannianDist p.1 p.2) :=
  continuous_riemannianDist.measurable

/-! ### `GL(m, ℝ)`-invariance, orthogonal bi-invariance, and inversion invariance -/

/-- `GL(m, ℝ)`-congruence invariance of `d_R`: `d_R(g A gᵀ, g B gᵀ) = d_R(A, B)` for all
`g ∈ GL(m, ℝ)` and `A, B ∈ 𝒫_m`. -/
theorem riemannianDist_glAction (g : Matrix.GeneralLinearGroup (Fin m) ℝ)
    (A B : TauCeti.PosDefMatrix m) :
    riemannianDist (glAction g A) (glAction g B) = riemannianDist A B := by
  have hgT : IsUnit ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hA : toMetricPosDef (glAction g A) =
      Matrix.PosDefMatrix.congr ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ) hgT (toMetricPosDef A) := by
    ext i j
    simp [Matrix.PosDefMatrix.coe_congr, coe_glAction]
  have hB : toMetricPosDef (glAction g B) =
      Matrix.PosDefMatrix.congr ((g : Matrix (Fin m) (Fin m) ℝ)ᵀ) hgT (toMetricPosDef B) := by
    ext i j
    simp [Matrix.PosDefMatrix.coe_congr, coe_glAction]
  simp only [riemannianDist, hA, hB]
  exact Matrix.PosDefMatrix.dist_congr _ hgT _ _

/-- Orthogonal bi-invariance of `d_R` (line 271): `d_R(k A kᵀ, k B kᵀ) = d_R(A, B)` for all
`k ∈ O(m)`. -/
theorem riemannianDist_orthConj (k : Matrix.orthogonalGroup (Fin m) ℝ)
    (A B : TauCeti.PosDefMatrix m) :
    riemannianDist (orthConj k A) (orthConj k B) = riemannianDist A B := by
  have hA : orthConj k A = glAction (orthToGL k) A := by
    apply posDefMatrix_ext
    simp [coe_orthConj, coe_glAction, coe_orthToGL]
  have hB : orthConj k B = glAction (orthToGL k) B := by
    apply posDefMatrix_ext
    simp [coe_orthConj, coe_glAction, coe_orthToGL]
  rw [hA, hB]
  exact riemannianDist_glAction (orthToGL k) A B

/-- Matrix inverse on `TauCeti.PosDefMatrix m`. -/
def posDefInv (A : TauCeti.PosDefMatrix m) : TauCeti.PosDefMatrix m :=
  mkPosDef (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ ((Matrix.posDef_inv_iff).mpr A.2)

@[simp]
theorem coe_posDefInv (A : TauCeti.PosDefMatrix m) :
    ((posDefInv A : TauCeti.PosDefMatrix m) : Matrix (Fin m) (Fin m) ℝ) =
      (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
  simp [posDefInv]

@[simp]
theorem posDefInv_posDefOne (m : ℕ) : posDefInv (posDefOne m) = posDefOne m := by
  apply posDefMatrix_ext
  simp

/-- Inversion invariance of `d_R`: `d_R(A⁻¹, B⁻¹) = d_R(A, B)`. -/
theorem riemannianDist_inv (A B : TauCeti.PosDefMatrix m) :
    riemannianDist (posDefInv A) (posDefInv B) = riemannianDist A B := by
  have hA : toMetricPosDef (posDefInv A) = (toMetricPosDef A)⁻¹ := by
    ext i j
    simp [Matrix.PosDefMatrix.coe_inv]
  have hB : toMetricPosDef (posDefInv B) = (toMetricPosDef B)⁻¹ := by
    ext i j
    simp [Matrix.PosDefMatrix.coe_inv]
  simp only [riemannianDist, hA, hB]
  exact Matrix.PosDefMatrix.dist_inv _ _

theorem riemannianDist_posDefInv_left (A : TauCeti.PosDefMatrix m) :
    riemannianDist (posDefInv A) (posDefOne m) = riemannianDist (posDefOne m) A := by
  calc
    riemannianDist (posDefInv A) (posDefOne m)
      = riemannianDist (posDefInv A) (posDefInv (posDefOne m)) := by rw [posDefInv_posDefOne]
    _ = riemannianDist A (posDefOne m) := riemannianDist_inv A (posDefOne m)
    _ = riemannianDist (posDefOne m) A := riemannianDist_comm A (posDefOne m)

/-! ### Eigenvalue formula for `d_R(I_m, A)` and `d_R(A, B)` -/

/-- Distance from the identity `I_m` in terms of the eigenvalues of `A`
(Eq. `\label{Riemannianmetric2}` at `A = I_m`): `d_R(I_m, A) = (∑_{j=1}^m [log λ_j(A)]^2)^{1/2}`. -/
theorem riemannianDist_posDefOne_left (A : TauCeti.PosDefMatrix m) :
    riemannianDist (posDefOne m) A = √(∑ i : Fin m, Real.log (A.2.1.eigenvalues i) ^ 2) := by
  have h1 : toMetricPosDef (posDefOne m) = (1 : Matrix.PosDefMatrix (Fin m)) := by
    ext i j
    simp [Matrix.PosDefMatrix.coe_one]
  rw [riemannianDist_comm, riemannianDist, h1]
  exact Matrix.PosDefMatrix.dist_one_right (toMetricPosDef A)

/-- Normalized relative matrix `A^{-1/2} B A^{-1/2}` in `TauCeti.PosDefMatrix m`. -/
def relPosDef (A B : TauCeti.PosDefMatrix m) : TauCeti.PosDefMatrix m :=
  coneConv (posDefInv A) B

theorem relPosDef_eq (A B : TauCeti.PosDefMatrix m) :
    relPosDef A B = coneConv (posDefInv A) B := by
  simp [relPosDef]

theorem glAction_posDefSqrtGL_relPosDef (A B : TauCeti.PosDefMatrix m) :
    glAction (posDefSqrtGL A) (relPosDef A B) = B := by
  apply posDefMatrix_ext
  have hinv_sqrt :
      (posDefSqrt (posDefInv A) : Matrix (Fin m) (Fin m) ℝ) =
        (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
    let S_inv := mkPosDef ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)⁻¹)
      ((Matrix.posDef_inv_iff).mpr (posDefSqrt A).2)
    have hsq : (S_inv : Matrix (Fin m) (Fin m) ℝ) * (S_inv : Matrix (Fin m) (Fin m) ℝ) =
        (posDefInv A : Matrix (Fin m) (Fin m) ℝ) := by
      simp only [S_inv, coe_mkPosDef, coe_posDefInv]
      rw [← Matrix.mul_inv_rev, posDefSqrt_mul_self]
    have huniq : S_inv = posDefSqrt (posDefInv A) := posDefSqrt_unique hsq
    have huniq_val := congrArg (fun M : TauCeti.PosDefMatrix m ↦ (M : Matrix (Fin m) (Fin m) ℝ))
      huniq.symm
    simpa only [S_inv, coe_mkPosDef] using huniq_val
  have hunit : IsUnit (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) := (posDefSqrt A).2.isUnit
  have hdet : IsUnit (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmul_inv :
      (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
        (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  have hinv_mul :
      (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  simp only [relPosDef, coe_glAction, coe_posDefSqrtGL, coe_coneConv, transpose_coe,
    Matrix.mul_assoc]
  rw [hinv_sqrt, ← Matrix.mul_assoc (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)
    (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)⁻¹, hmul_inv, Matrix.one_mul,
    hinv_mul, Matrix.mul_one]

/-- Distance `d_R(A, B)` equals the distance from `I_m` to `A^{-1/2} B A^{-1/2}`, hence is
`√(∑_j [log λ_j(A^{-1/2} B A^{-1/2})]^2)` (Eq. `\label{Riemannianmetric2}`). -/
theorem riemannianDist_eq_posDefOne_relPosDef (A B : TauCeti.PosDefMatrix m) :
    riemannianDist A B = riemannianDist (posDefOne m) (relPosDef A B) := by
  have hA1 : glAction (posDefSqrtGL A) (posDefOne m) = A := by
    apply posDefMatrix_ext
    simp only [coe_glAction, coe_posDefSqrtGL, coe_posDefOne, transpose_coe,
      Matrix.mul_one, posDefSqrt_mul_self]
  calc
    riemannianDist A B
      = riemannianDist (glAction (posDefSqrtGL A) (posDefOne m))
          (glAction (posDefSqrtGL A) (relPosDef A B)) := by
        rw [hA1, glAction_posDefSqrtGL_relPosDef]
    _ = riemannianDist (posDefOne m) (relPosDef A B) :=
        riemannianDist_glAction (posDefSqrtGL A) _ _

theorem riemannianDist_eq_sqrt_sum_log_eigenvalues (A B : TauCeti.PosDefMatrix m) :
    riemannianDist A B =
      √(∑ i : Fin m, Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2) := by
  rw [riemannianDist_eq_posDefOne_relPosDef, riemannianDist_posDefOne_left]

/-! ### Proposition 2.3: Left-translation invariance under cone product -/

/-- **Proposition 2.3 (left-translation invariance, deterministic form)**
(`\label{prop:invariancemetrics}`, line 277): for every `X, A, B ∈ 𝒫_m`,
`d_R(X ∘ A, X ∘ B) = d_R(A, B)`. -/
theorem riemannianDist_coneConv_left (X A B : TauCeti.PosDefMatrix m) :
    riemannianDist (coneConv X A) (coneConv X B) = riemannianDist A B := by
  have hXA : coneConv X A = glAction (posDefSqrtGL X) A := by
    apply posDefMatrix_ext
    simp only [coe_coneConv, coe_glAction, coe_posDefSqrtGL, transpose_coe]
  have hXB : coneConv X B = glAction (posDefSqrtGL X) B := by
    apply posDefMatrix_ext
    simp only [coe_coneConv, coe_glAction, coe_posDefSqrtGL, transpose_coe]
  rw [hXA, hXB]
  exact riemannianDist_glAction (posDefSqrtGL X) A B

/-- **Proposition 2.3 (left-translation invariance, distributional form)**: for any random
matrices `A, B, X` in `𝒫_m`, `d_R(X ∘ A, X ∘ B) ≟ d_R(A, B)` in distribution. -/
theorem riemannianDist_coneConv_left_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B X : Ω → TauCeti.PosDefMatrix m}
    (hA : Measurable A) (hB : Measurable B) :
    IdentDistrib (fun ω ↦ riemannianDist (coneConv (X ω) (A ω)) (coneConv (X ω) (B ω)))
      (fun ω ↦ riemannianDist (A ω) (B ω)) P P := by
  have heq : (fun ω ↦ riemannianDist (coneConv (X ω) (A ω)) (coneConv (X ω) (B ω))) =
      (fun ω ↦ riemannianDist (A ω) (B ω)) := by
    ext ω
    exact riemannianDist_coneConv_left (X ω) (A ω) (B ω)
  rw [heq]
  exact IdentDistrib.refl (measurable_riemannianDist.comp (hA.prodMk hB)).aemeasurable

/-! ### Remark 2.4: Thompson metric `d_T` and comparison with `d_R` -/

private def logEigNN (A B : TauCeti.PosDefMatrix m) (i : Fin m) : NNReal :=
  Real.toNNReal |Real.log ((relPosDef A B).2.1.eigenvalues i)|

/-- The **Thompson metric** `d_T(A, B) = max_j |log λ_j(A^{-1/2} B A^{-1/2})|` on `𝒫_m`
(Remark 2.4, lines 318–320). -/
def thompsonDist (A B : TauCeti.PosDefMatrix m) : ℝ :=
  ((Finset.univ.sup (logEigNN A B) : NNReal) : ℝ)

theorem thompsonDist_nonneg (A B : TauCeti.PosDefMatrix m) : 0 ≤ thompsonDist A B := by
  unfold thompsonDist
  exact NNReal.coe_nonneg _

theorem abs_log_eigenvalue_le_thompsonDist (A B : TauCeti.PosDefMatrix m) (i : Fin m) :
    |Real.log ((relPosDef A B).2.1.eigenvalues i)| ≤ thompsonDist A B := by
  unfold thompsonDist
  rw [← Real.coe_toNNReal _ (abs_nonneg _)]
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := logEigNN A B) (Finset.mem_univ i))

/-- **Remark 2.4 (lower bound, line 324)**: `d_T(A, B) ≤ d_R(A, B)`. -/
theorem thompsonDist_le_riemannianDist (A B : TauCeti.PosDefMatrix m) :
    thompsonDist A B ≤ riemannianDist A B := by
  rw [riemannianDist_eq_sqrt_sum_log_eigenvalues]
  refine Real.le_sqrt_of_sq_le ?_
  have hle_nn : Finset.univ.sup (logEigNN A B) ≤
      Real.toNNReal √(∑ i : Fin m, Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2) := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe]
    simp only [logEigNN, Real.coe_toNNReal _ (abs_nonneg _),
      Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [sq_abs]
    exact Finset.single_le_sum
      (f := fun j : Fin m ↦ Real.log ((relPosDef A B).2.1.eigenvalues j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hle : thompsonDist A B ≤
      √(∑ i : Fin m, Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2) := by
    unfold thompsonDist
    have h1 := NNReal.coe_le_coe.mpr hle_nn
    rwa [Real.coe_toNNReal _ (Real.sqrt_nonneg _)] at h1
  calc
    (thompsonDist A B) ^ 2 ≤
        (√(∑ i : Fin m, Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2)) ^ 2 := by
      nlinarith [thompsonDist_nonneg A B, Real.sqrt_nonneg
        (∑ i : Fin m, Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2)]
    _ = ∑ i : Fin m, Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- **Remark 2.4 (upper bound, line 324)**: `d_R(A, B) ≤ √m * d_T(A, B)`. -/
theorem riemannianDist_le_sqrt_mul_thompsonDist (A B : TauCeti.PosDefMatrix m) :
    riemannianDist A B ≤ √(m : ℝ) * thompsonDist A B := by
  rw [riemannianDist_eq_sqrt_sum_log_eigenvalues]
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (thompsonDist_nonneg A B), ?_⟩
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2 ≤ (thompsonDist A B) ^ 2 := by
    intro i _
    have habs := abs_log_eigenvalue_le_thompsonDist A B i
    calc
      Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2
        = |Real.log ((relPosDef A B).2.1.eigenvalues i)| ^ 2 := (sq_abs _).symm
      _ ≤ (thompsonDist A B) ^ 2 := by
        nlinarith [abs_nonneg (Real.log ((relPosDef A B).2.1.eigenvalues i))]
  calc
    ∑ i : Fin m, Real.log ((relPosDef A B).2.1.eigenvalues i) ^ 2
      ≤ ∑ _i : Fin m, (thompsonDist A B) ^ 2 := Finset.sum_le_sum hterm
    _ = (m : ℝ) * (thompsonDist A B) ^ 2 := by simp
    _ = (√(m : ℝ)) ^ 2 * (thompsonDist A B) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    _ = (√(m : ℝ) * thompsonDist A B) ^ 2 := by ring

/-! ### Wave 2 polish: `A⁻¹ * B` spectrum and Thompson metric properties -/

/-- Underlying matrix of `(posDefInv A)^{1/2}` is `(A^{1/2})⁻¹`. -/
theorem coe_posDefSqrt_posDefInv (A : TauCeti.PosDefMatrix m) :
    (posDefSqrt (posDefInv A) : Matrix (Fin m) (Fin m) ℝ) =
      (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)⁻¹ := by
  let S_inv := mkPosDef ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)⁻¹)
    ((Matrix.posDef_inv_iff).mpr (posDefSqrt A).2)
  have hsq : (S_inv : Matrix (Fin m) (Fin m) ℝ) * (S_inv : Matrix (Fin m) (Fin m) ℝ) =
      (posDefInv A : Matrix (Fin m) (Fin m) ℝ) := by
    simp only [S_inv, coe_mkPosDef, coe_posDefInv]
    rw [← Matrix.mul_inv_rev, posDefSqrt_mul_self]
  have huniq : S_inv = posDefSqrt (posDefInv A) := posDefSqrt_unique hsq
  simpa only [S_inv, coe_mkPosDef] using
    congrArg (fun M : TauCeti.PosDefMatrix m ↦ (M : Matrix (Fin m) (Fin m) ℝ)) huniq.symm

/-- **Similarity of `A⁻¹ B` and `A^{-1/2} B A^{-1/2}`** (`main.tex`, lines 266–271):
`A⁻¹ * B = A^{-1/2} * (A^{-1/2} B A^{-1/2}) * A^{1/2}`, so they share the same characteristic
polynomial. -/
theorem charpoly_inv_mul_eq_relPosDef (A B : TauCeti.PosDefMatrix m) :
    ((A : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)).charpoly =
      (relPosDef A B : Matrix (Fin m) (Fin m) ℝ).charpoly := by
  let S : Matrix (Fin m) (Fin m) ℝ := posDefSqrt A
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp (posDefSqrt A).2.isUnit
  have hmul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hrel : (relPosDef A B : Matrix (Fin m) (Fin m) ℝ) =
      S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * S⁻¹ := by
    simp only [relPosDef, coe_coneConv, coe_posDefSqrt_posDefInv, S]
  have hAinv : (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← posDefSqrt_mul_self A, Matrix.mul_inv_rev]
  have hsim : (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) =
      (S⁻¹ * (relPosDef A B : Matrix (Fin m) (Fin m) ℝ)) * S := by
    rw [hAinv, hrel]
    calc
      S⁻¹ * S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)
        = S⁻¹ * S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * (S⁻¹ * S) := by
          rw [hinv_mul, Matrix.mul_one]
      _ = S⁻¹ * (S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * S⁻¹) * S := by
          simp only [Matrix.mul_assoc]
  rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul]

/-- `A⁻¹ * B` and `A^{-1/2} B A^{-1/2}` have the same real spectrum (`main.tex`, line 267). -/
theorem spectrum_inv_mul_eq_relPosDef (A B : TauCeti.PosDefMatrix m) :
    spectrum ℝ ((A : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)) =
      spectrum ℝ (relPosDef A B : Matrix (Fin m) (Fin m) ℝ) := by
  let S : Matrix (Fin m) (Fin m) ℝ := posDefSqrt A
  have hS : IsUnit S := (posDefSqrt A).2.isUnit
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hmul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
  have hinv_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hSinv : IsUnit S⁻¹ := ⟨⟨S⁻¹, S, hinv_mul, hmul_inv⟩, rfl⟩
  have hrel : (relPosDef A B : Matrix (Fin m) (Fin m) ℝ) =
      S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * S⁻¹ := by
    simp only [relPosDef, coe_coneConv, coe_posDefSqrt_posDefInv, S]
  have hAinv : (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ = S⁻¹ * S⁻¹ := by
    rw [← posDefSqrt_mul_self A, Matrix.mul_inv_rev]
  have hsim : (A : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) =
      S⁻¹ * (relPosDef A B : Matrix (Fin m) (Fin m) ℝ) * S := by
    rw [hAinv, hrel]
    calc
      S⁻¹ * S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ)
        = S⁻¹ * S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * (S⁻¹ * S) := by
          rw [hinv_mul, Matrix.mul_one]
      _ = S⁻¹ * (S⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * S⁻¹) * S := by
          simp only [Matrix.mul_assoc]
  ext r
  rw [spectrum.mem_iff, spectrum.mem_iff, hsim]
  have hconj : algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) r -
      S⁻¹ * (relPosDef A B : Matrix (Fin m) (Fin m) ℝ) * S =
      S⁻¹ * (algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) r -
        (relPosDef A B : Matrix (Fin m) (Fin m) ℝ)) * S := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.mul_assoc, hinv_mul]
  rw [hconj]
  refine not_congr ⟨fun hu ↦ ?_, fun hu ↦ (hSinv.mul hu).mul hS⟩
  have hback : algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) r -
      (relPosDef A B : Matrix (Fin m) (Fin m) ℝ) =
      S * (S⁻¹ * (algebraMap ℝ (Matrix (Fin m) (Fin m) ℝ) r -
        (relPosDef A B : Matrix (Fin m) (Fin m) ℝ)) * S) * S⁻¹ := by
    simp only [Matrix.mul_assoc, hmul_inv, Matrix.mul_one]
    rw [← Matrix.mul_assoc S S⁻¹, hmul_inv, Matrix.one_mul]
  rw [hback]
  exact (hS.mul hu).mul hSinv

theorem thompsonDist_def (A B : TauCeti.PosDefMatrix m) :
    thompsonDist A B =
      ((Finset.univ.sup fun i : Fin m ↦
        Real.toNNReal |Real.log ((relPosDef A B).2.1.eigenvalues i)| : NNReal) : ℝ) := by
  rfl

private lemma eigenvalues₀_congr_posDef {P Q : TauCeti.PosDefMatrix m} (h : P = Q) :
    P.2.1.eigenvalues₀ = Q.2.1.eigenvalues₀ := by
  subst h
  rfl

private lemma posDefSqrt_posDefInv_sandwich (A : TauCeti.PosDefMatrix m) :
    (posDefSqrt (posDefInv A) : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ) *
        (posDefSqrt (posDefInv A) : Matrix (Fin m) (Fin m) ℝ) =
      1 := by
  let SA : Matrix (Fin m) (Fin m) ℝ := posDefSqrt A
  have hdet : IsUnit SA.det := (Matrix.isUnit_iff_isUnit_det SA).mp (posDefSqrt A).2.isUnit
  simp only [coe_posDefSqrt_posDefInv, ← posDefSqrt_mul_self A, Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv SA hdet, Matrix.mul_one, Matrix.nonsing_inv_mul SA hdet]

/-- Orthogonal conjugation preserves ordered eigenvalues `eigenvalues₀`. -/
theorem eigenvalues₀_orthConj (k : Matrix.orthogonalGroup (Fin m) ℝ)
    (A : TauCeti.PosDefMatrix m) :
    (orthConj k A).2.1.eigenvalues₀ = A.2.1.eigenvalues₀ := by
  have hk_mul : (k : Matrix (Fin m) (Fin m) ℝ)ᵀ * (k : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp k.2
  have hchar : (orthConj k A : Matrix (Fin m) (Fin m) ℝ).charpoly =
      (A : Matrix (Fin m) (Fin m) ℝ).charpoly := by
    rw [coe_orthConj, Matrix.charpoly_mul_comm
      ((k : Matrix (Fin m) (Fin m) ℝ) * (A : Matrix (Fin m) (Fin m) ℝ))
      (k : Matrix (Fin m) (Fin m) ℝ)ᵀ, ← Matrix.mul_assoc, hk_mul, Matrix.one_mul]
  have hlist : List.ofFn (orthConj k A).2.1.eigenvalues₀ = List.ofFn A.2.1.eigenvalues₀ := by
    rw [← (orthConj k A).2.1.sort_roots_charpoly_eq_eigenvalues₀,
      ← A.2.1.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  exact List.ofFn_injective hlist

/-- Ordered eigenvalues of `A⁻¹` are the reversed reciprocals of those of `A`. -/
theorem eigenvalues₀_posDefInv (A : TauCeti.PosDefMatrix m)
    (i : Fin (Fintype.card (Fin m))) :
    (posDefInv A).2.1.eigenvalues₀ i = (A.2.1.eigenvalues₀ (Fin.rev i))⁻¹ := by
  let hA := A.2.1
  let U : Matrix (Fin m) (Fin m) ℝ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal hA.eigenvalues
  let Dinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun j ↦ (hA.eigenvalues j)⁻¹
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : (A : Matrix (Fin m) (Fin m) ℝ) = U * D * Uᵀ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
  have hD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext j k
    by_cases hjk : j = k
    · subst hjk
      simp [mul_inv_cancel₀ (A.2.eigenvalues_pos j).ne']
    · simp [Matrix.diagonal_apply_ne _ hjk, Matrix.one_apply_ne hjk]
  have hAinv_mul : (A : Matrix (Fin m) (Fin m) ℝ) * (U * Dinv * Uᵀ) = 1 := by
    rw [hspec]
    calc
      (U * D * Uᵀ) * (U * Dinv * Uᵀ)
        = U * (D * ((Uᵀ * U) * Dinv)) * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (D * Dinv) * Uᵀ := by rw [hU2, Matrix.one_mul]
      _ = 1 := by rw [hD, Matrix.mul_one, hU1]
  have hAinv : (posDefInv A : Matrix (Fin m) (Fin m) ℝ) = U * Dinv * Uᵀ := by
    rw [coe_posDefInv]
    exact Matrix.inv_eq_right_inv hAinv_mul
  have hchar : (posDefInv A : Matrix (Fin m) (Fin m) ℝ).charpoly = Dinv.charpoly := by
    rw [hAinv, Matrix.charpoly_mul_comm (U * Dinv) Uᵀ, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  let d : Fin (Fintype.card (Fin m)) → ℝ := fun j ↦ (A.2.1.eigenvalues₀ (Fin.rev j))⁻¹
  have hroots_inv : (posDefInv A : Matrix (Fin m) (Fin m) ℝ).charpoly.roots =
      Finset.univ.val.map (posDefInv A).2.1.eigenvalues₀ := by
    simpa using (posDefInv A).2.1.roots_charpoly_eq_eigenvalues₀
  have hroots_Dinv : Dinv.charpoly.roots = Finset.univ.val.map fun j ↦ (hA.eigenvalues j)⁻¹ := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C]
    ext x
    simp
  let eqv : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have heqv_apply : ∀ j : Fin (Fintype.card (Fin m)),
      hA.eigenvalues (eqv j) = hA.eigenvalues₀ j := fun j ↦
    hA.eigenvalues_apply_equivOfCardEq j
  let σ : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    (Equiv.mk Fin.rev Fin.rev Fin.rev_rev Fin.rev_rev).trans eqv
  have hmap_eq : (Finset.univ.val.map fun j ↦ (hA.eigenvalues j)⁻¹) = Finset.univ.val.map d := by
    conv_lhs => rw [← Finset.map_univ_equiv σ]
    simp only [Finset.map_val, Multiset.map_map, Function.comp_def, Equiv.coe_toEmbedding]
    refine congrArg (fun f ↦ Finset.univ.val.map f) (funext fun j ↦ ?_)
    simp [σ, d, heqv_apply]
  have hmset : (↑(List.ofFn (posDefInv A).2.1.eigenvalues₀) : Multiset ℝ) =
      (↑(List.ofFn d) : Multiset ℝ) := by
    have h1 := hroots_inv.symm.trans (congrArg Polynomial.roots hchar |>.trans hroots_Dinv)
    rw [hmap_eq] at h1
    simpa only [Fin.univ_def, Multiset.map_coe, ← List.ofFn_eq_map] using h1
  have hperm : List.Perm (List.ofFn (posDefInv A).2.1.eigenvalues₀) (List.ofFn d) :=
    Multiset.coe_eq_coe.mp hmset
  have hp1 : List.Pairwise (· ≥ ·) (List.ofFn (posDefInv A).2.1.eigenvalues₀) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ (posDefInv A).2.1.eigenvalues₀_antitone hij.le
  have hpos_e0 : ∀ j : Fin (Fintype.card (Fin m)), 0 < A.2.1.eigenvalues₀ j := fun j ↦ by
    rw [← heqv_apply j]
    exact A.2.eigenvalues_pos (eqv j)
  have hd_anti : Antitone d := fun j k hjk ↦
    inv_anti₀ (hpos_e0 (Fin.rev j)) (A.2.1.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hjk))
  have hp2 : List.Pairwise (· ≥ ·) (List.ofFn d) :=
    List.pairwise_ofFn.mpr fun _ _ hij ↦ hd_anti hij.le
  have hlist_eq : List.ofFn (posDefInv A).2.1.eigenvalues₀ = List.ofFn d :=
    hperm.eq_of_pairwise' hp1 hp2
  exact congrFun (List.ofFn_injective hlist_eq) i

/-- Helper: `relPosDef` commutes with `GL(m, ℝ)` congruence up to orthogonal conjugation. -/
private theorem exists_orthConj_relPosDef_glAction (g : Matrix.GeneralLinearGroup (Fin m) ℝ)
    (A B : TauCeti.PosDefMatrix m) :
    ∃ k : Matrix.orthogonalGroup (Fin m) ℝ,
      relPosDef (glAction g A) (glAction g B) = orthConj k (relPosDef A B) := by
  let A' := glAction g A
  let B' := glAction g B
  let SA : Matrix (Fin m) (Fin m) ℝ := posDefSqrt A
  let SA'inv : Matrix (Fin m) (Fin m) ℝ := posDefSqrt (posDefInv A')
  let Umat : Matrix (Fin m) (Fin m) ℝ := SA * (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * SA'inv
  have hSAt : SAᵀ = SA := transpose_coe (posDefSqrt A)
  have hSA'invt : SA'invᵀ = SA'inv := transpose_coe (posDefSqrt (posDefInv A'))
  have hUt : Umatᵀ = SA'inv * (g : Matrix (Fin m) (Fin m) ℝ) * SA := by
    simp only [Umat, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, hSAt,
      hSA'invt]
  have hUtU : Umatᵀ * Umat = 1 := by
    rw [hUt]
    calc
      SA'inv * (g : Matrix (Fin m) (Fin m) ℝ) * SA * Umat
        = SA'inv * ((g : Matrix (Fin m) (Fin m) ℝ) * (SA * SA) *
            (g : Matrix (Fin m) (Fin m) ℝ)ᵀ) * SA'inv := by
          simp only [Umat, Matrix.mul_assoc]
      _ = SA'inv * (A' : Matrix (Fin m) (Fin m) ℝ) * SA'inv := by
          rw [posDefSqrt_mul_self A]
          simp only [A', coe_glAction]
      _ = 1 := posDefSqrt_posDefInv_sandwich A'
  let k : Matrix.orthogonalGroup (Fin m) ℝ := ⟨Umatᵀ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact hUtU⟩
  refine ⟨k, posDefMatrix_ext ?_⟩
  have hSA_det : IsUnit SA.det := (Matrix.isUnit_iff_isUnit_det SA).mp (posDefSqrt A).2.isUnit
  have hSA_mul : SA * SA⁻¹ = 1 := Matrix.mul_nonsing_inv SA hSA_det
  have hinv_SA : SA⁻¹ * SA = 1 := Matrix.nonsing_inv_mul SA hSA_det
  have hrelAB : (relPosDef A B : Matrix (Fin m) (Fin m) ℝ) =
      SA⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * SA⁻¹ := by
    simp only [relPosDef, coe_coneConv, coe_posDefSqrt_posDefInv, SA]
  calc
    (relPosDef (glAction g A) (glAction g B) : Matrix (Fin m) (Fin m) ℝ)
      = SA'inv * ((g : Matrix (Fin m) (Fin m) ℝ) * (B : Matrix (Fin m) (Fin m) ℝ) *
          (g : Matrix (Fin m) (Fin m) ℝ)ᵀ) * SA'inv := by
        simp only [relPosDef, coe_coneConv, A', coe_glAction, SA'inv]
    _ = SA'inv * (g : Matrix (Fin m) (Fin m) ℝ) * (SA * SA⁻¹) *
          (B : Matrix (Fin m) (Fin m) ℝ) * (SA⁻¹ * SA) *
          (g : Matrix (Fin m) (Fin m) ℝ)ᵀ * SA'inv := by
        rw [hSA_mul, hinv_SA, Matrix.mul_one, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = Umatᵀ * (relPosDef A B : Matrix (Fin m) (Fin m) ℝ) * Umat := by
        rw [hUt, hrelAB]
        simp only [Umat, Matrix.mul_assoc]
    _ = (orthConj k (relPosDef A B) : Matrix (Fin m) (Fin m) ℝ) := by
        simp only [coe_orthConj, k, Matrix.transpose_transpose]

/-- Helper: `relPosDef B A` is orthogonally conjugate to `(relPosDef A B)⁻¹`. -/
private theorem exists_orthConj_relPosDef_symm (A B : TauCeti.PosDefMatrix m) :
    ∃ k : Matrix.orthogonalGroup (Fin m) ℝ,
      relPosDef B A = orthConj k (posDefInv (relPosDef A B)) := by
  let M := relPosDef A B
  let SAinv : Matrix (Fin m) (Fin m) ℝ := posDefSqrt (posDefInv A)
  let SB : Matrix (Fin m) (Fin m) ℝ := posDefSqrt B
  let SMinv : Matrix (Fin m) (Fin m) ℝ := posDefSqrt (posDefInv M)
  let Umat : Matrix (Fin m) (Fin m) ℝ := SB * SAinv * SMinv
  have hSBt : SBᵀ = SB := transpose_coe (posDefSqrt B)
  have hSAinvt : SAinvᵀ = SAinv := transpose_coe (posDefSqrt (posDefInv A))
  have hSMinvt : SMinvᵀ = SMinv := transpose_coe (posDefSqrt (posDefInv M))
  have hUt : Umatᵀ = SMinv * SAinv * SB := by
    simp only [Umat, Matrix.transpose_mul, hSBt, hSAinvt, hSMinvt, Matrix.mul_assoc]
  have hdet_B : IsUnit SB.det := (Matrix.isUnit_iff_isUnit_det SB).mp (posDefSqrt B).2.isUnit
  have hUtU : Umatᵀ * Umat = 1 := by
    rw [hUt]
    calc
      SMinv * SAinv * SB * Umat
        = SMinv * (SAinv * (SB * SB) * SAinv) * SMinv := by simp only [Umat, Matrix.mul_assoc]
      _ = SMinv * (M : Matrix (Fin m) (Fin m) ℝ) * SMinv := by
          rw [posDefSqrt_mul_self B]
          simp only [M, relPosDef, coe_coneConv, SAinv]
      _ = 1 := posDefSqrt_posDefInv_sandwich M
  have hk_orth : Umat ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mpr hUtU
  refine ⟨⟨Umat, hk_orth⟩, posDefMatrix_ext ?_⟩
  have hUU : Umat * Umatᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hk_orth
  have hUt_eq : Umatᵀ * (relPosDef B A : Matrix (Fin m) (Fin m) ℝ) * Umat =
      (posDefInv M : Matrix (Fin m) (Fin m) ℝ) := by
    rw [hUt]
    have hB_mid : SB * (posDefSqrt (posDefInv B) : Matrix (Fin m) (Fin m) ℝ) = 1 := by
      simp only [SB, coe_posDefSqrt_posDefInv]
      exact Matrix.mul_nonsing_inv _ hdet_B
    have hB_mid' : (posDefSqrt (posDefInv B) : Matrix (Fin m) (Fin m) ℝ) * SB = 1 := by
      simp only [SB, coe_posDefSqrt_posDefInv]
      exact Matrix.nonsing_inv_mul _ hdet_B
    have hA_mid : SAinv * (A : Matrix (Fin m) (Fin m) ℝ) * SAinv = 1 :=
      posDefSqrt_posDefInv_sandwich A
    calc
      SMinv * SAinv * SB * (relPosDef B A : Matrix (Fin m) (Fin m) ℝ) * (SB * SAinv * SMinv)
        = SMinv * SAinv * (SB * (posDefSqrt (posDefInv B) : Matrix (Fin m) (Fin m) ℝ)) *
            (A : Matrix (Fin m) (Fin m) ℝ) *
            ((posDefSqrt (posDefInv B) : Matrix (Fin m) (Fin m) ℝ) * SB) * SAinv * SMinv := by
          simp only [relPosDef, coe_coneConv, Matrix.mul_assoc]
      _ = SMinv * SAinv * (A : Matrix (Fin m) (Fin m) ℝ) * SAinv * SMinv := by
          rw [hB_mid, hB_mid', Matrix.mul_one, Matrix.mul_one]
      _ = SMinv * (SAinv * (A : Matrix (Fin m) (Fin m) ℝ) * SAinv) * SMinv := by
          simp only [Matrix.mul_assoc]
      _ = SMinv * SMinv := by rw [hA_mid, Matrix.mul_one]
      _ = (posDefInv M : Matrix (Fin m) (Fin m) ℝ) := by
          rw [coe_posDefInv, ← posDefSqrt_mul_self M, Matrix.mul_inv_rev]
          simp only [SMinv, coe_posDefSqrt_posDefInv]
  calc
    (relPosDef B A : Matrix (Fin m) (Fin m) ℝ)
      = (Umat * Umatᵀ) * (relPosDef B A : Matrix (Fin m) (Fin m) ℝ) * (Umat * Umatᵀ) := by
        rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = Umat * (Umatᵀ * (relPosDef B A : Matrix (Fin m) (Fin m) ℝ) * Umat) * Umatᵀ := by
        simp only [Matrix.mul_assoc]
    _ = (orthConj ⟨Umat, hk_orth⟩ (posDefInv M) : Matrix (Fin m) (Fin m) ℝ) := by
        rw [hUt_eq]
        simp [coe_orthConj]

/-- `relPosDef (posDefInv A) (posDefInv B) = posDefInv (relPosDef A B)`. -/
theorem relPosDef_posDefInv (A B : TauCeti.PosDefMatrix m) :
    relPosDef (posDefInv A) (posDefInv B) = posDefInv (relPosDef A B) := by
  apply posDefMatrix_ext
  have hinv_inv : posDefInv (posDefInv A) = A := by
    apply posDefMatrix_ext
    have hdetA0 : IsUnit (A : Matrix (Fin m) (Fin m) ℝ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp A.2.isUnit
    rw [coe_posDefInv, coe_posDefInv]
    exact Matrix.inv_eq_left_inv (Matrix.mul_nonsing_inv _ hdetA0)
  rw [relPosDef, hinv_inv, coe_coneConv, coe_posDefInv, coe_posDefInv]
  refine (Matrix.inv_eq_left_inv ?_).symm
  have hdetA : IsUnit (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDefSqrt A).2.isUnit
  have hdetB : IsUnit (B : Matrix (Fin m) (Fin m) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp B.2.isUnit
  simp only [relPosDef, coe_coneConv, coe_posDefSqrt_posDefInv, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)
    (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)⁻¹, Matrix.mul_nonsing_inv _ hdetA, Matrix.one_mul,
    ← Matrix.mul_assoc (B : Matrix (Fin m) (Fin m) ℝ)⁻¹ (B : Matrix (Fin m) (Fin m) ℝ),
    Matrix.nonsing_inv_mul _ hdetB, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdetA]

/-- Helper: express `thompsonDist A B` using sorted eigenvalues `eigenvalues₀`. -/
private theorem thompsonDist_eq_sup_eigenvalues₀ (A B : TauCeti.PosDefMatrix m) :
    thompsonDist A B =
      ((Finset.univ.sup fun i : Fin (Fintype.card (Fin m)) ↦
        Real.toNNReal |Real.log ((relPosDef A B).2.1.eigenvalues₀ i)| : NNReal) : ℝ) := by
  rw [thompsonDist_def]
  congr 1
  let eqv : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have heq (i : Fin (Fintype.card (Fin m))) :
      (relPosDef A B).2.1.eigenvalues (eqv i) = (relPosDef A B).2.1.eigenvalues₀ i :=
    (relPosDef A B).2.1.eigenvalues_apply_equivOfCardEq i
  refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
  · have hj := Finset.le_sup (f := fun i : Fin (Fintype.card (Fin m)) ↦
        Real.toNNReal |Real.log ((relPosDef A B).2.1.eigenvalues₀ i)|)
      (Finset.mem_univ (eqv.symm j))
    simpa only [← heq (eqv.symm j), Equiv.apply_symm_apply] using hj
  · have hi := Finset.le_sup (f := fun j : Fin m ↦
        Real.toNNReal |Real.log ((relPosDef A B).2.1.eigenvalues j)|)
      (Finset.mem_univ (eqv i))
    simpa only [heq i] using hi

/-- `GL(m, ℝ)`-congruence invariance of the Thompson metric `d_T` (Remark 2.4). -/
theorem thompsonDist_glAction (g : Matrix.GeneralLinearGroup (Fin m) ℝ)
    (A B : TauCeti.PosDefMatrix m) :
    thompsonDist (glAction g A) (glAction g B) = thompsonDist A B := by
  obtain ⟨k, hk⟩ := exists_orthConj_relPosDef_glAction g A B
  rw [thompsonDist_eq_sup_eigenvalues₀, thompsonDist_eq_sup_eigenvalues₀]
  have heig : (relPosDef (glAction g A) (glAction g B)).2.1.eigenvalues₀ =
      (relPosDef A B).2.1.eigenvalues₀ :=
    (eigenvalues₀_congr_posDef hk).trans (eigenvalues₀_orthConj k (relPosDef A B))
  simp only [heig]

/-- Orthogonal bi-invariance of the Thompson metric `d_T` (Remark 2.4). -/
theorem thompsonDist_orthConj (k : Matrix.orthogonalGroup (Fin m) ℝ)
    (A B : TauCeti.PosDefMatrix m) :
    thompsonDist (orthConj k A) (orthConj k B) = thompsonDist A B := by
  have hA : orthConj k A = glAction (orthToGL k) A := by
    apply posDefMatrix_ext
    simp [coe_orthConj, coe_glAction, coe_orthToGL]
  have hB : orthConj k B = glAction (orthToGL k) B := by
    apply posDefMatrix_ext
    simp [coe_orthConj, coe_glAction, coe_orthToGL]
  rw [hA, hB]
  exact thompsonDist_glAction (orthToGL k) A B

/-- Inversion invariance of the Thompson metric `d_T`: `d_T(A⁻¹, B⁻¹) = d_T(A, B)`. -/
theorem thompsonDist_inv (A B : TauCeti.PosDefMatrix m) :
    thompsonDist (posDefInv A) (posDefInv B) = thompsonDist A B := by
  rw [thompsonDist_eq_sup_eigenvalues₀, thompsonDist_eq_sup_eigenvalues₀]
  congr 1
  have heig (i : Fin (Fintype.card (Fin m))) :
      (relPosDef (posDefInv A) (posDefInv B)).2.1.eigenvalues₀ i =
        ((relPosDef A B).2.1.eigenvalues₀ (Fin.rev i))⁻¹ := by
    have h0 := congrFun (eigenvalues₀_congr_posDef (relPosDef_posDefInv A B)) i
    rw [h0, eigenvalues₀_posDefInv]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
  · rw [heig i, Real.log_inv, abs_neg]
    exact Finset.le_sup (f := fun j : Fin (Fintype.card (Fin m)) ↦
        Real.toNNReal |Real.log ((relPosDef A B).2.1.eigenvalues₀ j)|)
      (Finset.mem_univ (Fin.rev i))
  · have h1 := Finset.le_sup (f := fun j : Fin (Fintype.card (Fin m)) ↦
        Real.toNNReal |Real.log ((relPosDef (posDefInv A) (posDefInv B)).2.1.eigenvalues₀ j)|)
      (Finset.mem_univ (Fin.rev i))
    rwa [heig (Fin.rev i), Fin.rev_rev, Real.log_inv, abs_neg] at h1

/-- Symmetry of the Thompson metric `d_T`: `d_T(A, B) = d_T(B, A)`. -/
theorem thompsonDist_comm (A B : TauCeti.PosDefMatrix m) :
    thompsonDist A B = thompsonDist B A := by
  obtain ⟨k, hk⟩ := exists_orthConj_relPosDef_symm A B
  rw [thompsonDist_eq_sup_eigenvalues₀, thompsonDist_eq_sup_eigenvalues₀]
  congr 1
  have heig (i : Fin (Fintype.card (Fin m))) :
      (relPosDef B A).2.1.eigenvalues₀ i =
        ((relPosDef A B).2.1.eigenvalues₀ (Fin.rev i))⁻¹ := by
    have h0 := congrFun (eigenvalues₀_congr_posDef hk) i
    rw [h0, eigenvalues₀_orthConj, eigenvalues₀_posDefInv]
  refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
  · have h1 := Finset.le_sup (f := fun j : Fin (Fintype.card (Fin m)) ↦
        Real.toNNReal |Real.log ((relPosDef B A).2.1.eigenvalues₀ j)|)
      (Finset.mem_univ (Fin.rev i))
    rwa [heig (Fin.rev i), Fin.rev_rev, Real.log_inv, abs_neg] at h1
  · rw [heig i, Real.log_inv, abs_neg]
    exact Finset.le_sup (f := fun j : Fin (Fintype.card (Fin m)) ↦
        Real.toNNReal |Real.log ((relPosDef A B).2.1.eigenvalues₀ j)|)
      (Finset.mem_univ (Fin.rev i))

@[simp]
theorem thompsonDist_self (A : TauCeti.PosDefMatrix m) : thompsonDist A A = 0 := by
  have hle := thompsonDist_le_riemannianDist A A
  rw [riemannianDist_self] at hle
  exact le_antisymm hle (thompsonDist_nonneg A A)

theorem thompsonDist_eq_zero_iff (A B : TauCeti.PosDefMatrix m) :
    thompsonDist A B = 0 ↔ A = B := by
  constructor
  · intro h
    have hle := riemannianDist_le_sqrt_mul_thompsonDist A B
    rw [h, mul_zero] at hle
    exact (riemannianDist_eq_zero_iff A B).mp (le_antisymm hle (riemannianDist_nonneg A B))
  · rintro rfl
    exact thompsonDist_self A

/-- Helper: Rayleigh quotient bounds from uniform eigenvalue bounds on `TauCeti.PosDefMatrix m`. -/
private theorem dotProduct_mulVec_bounds_of_eigenvalues (M : TauCeti.PosDefMatrix m)
    {c₁ c₂ : ℝ} (hM : ∀ i : Fin m, c₁ ≤ M.2.1.eigenvalues i ∧ M.2.1.eigenvalues i ≤ c₂)
    (y : Fin m → ℝ) :
    c₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((M : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) ∧
      y ⬝ᵥ ((M : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) ≤ c₂ * (y ⬝ᵥ y) := by
  let e := M.2.1.eigenvectorBasis
  let w : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm y
  have hMe (j : Fin m) :
      (M : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin (e j) = M.2.1.eigenvalues j • e j :=
    WithLp.ofLp_injective 2 (by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using M.2.1.mulVec_eigenvectorBasis j)
  have hquad : y ⬝ᵥ ((M : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) =
      ∑ i : Fin m, M.2.1.eigenvalues i * ‖e.repr w i‖ ^ 2 := by
    have heq : y ⬝ᵥ ((M : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) =
        @inner ℝ _ _ w ((M : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin w) := by
      simp [w, PiLp.inner_apply, dotProduct, Matrix.mulVec, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, mul_comm]
    rw [heq]
    conv_lhs => rw [← e.sum_repr' w]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [hMe i, real_inner_smul_right, e.orthonormal.inner_eq_zero hj,
        mul_zero, mul_zero, mul_zero]) (by simp),
      hMe i, real_inner_smul_right, real_inner_self_eq_norm_sq, e.norm_eq_one i, one_pow,
      mul_one, ← e.repr_apply_apply w i, Real.norm_eq_abs, sq_abs]
    ring
  have hnorm : y ⬝ᵥ y = ∑ i : Fin m, ‖e.repr w i‖ ^ 2 := by
    have heq : y ⬝ᵥ y = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [w, dotProduct, Real.norm_eq_abs, sq]
    rw [heq, ← e.repr.norm_map w, EuclideanSpace.norm_sq_eq]
  rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i).1 (sq_nonneg _),
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM i).2 (sq_nonneg _)⟩

/-- Helper: quadratic-form equivalence from a Thompson distance bound. -/
private theorem quadForm_le_exp_thompsonDist (A B : TauCeti.PosDefMatrix m) (x : Fin m → ℝ) :
    Real.exp (-thompsonDist A B) * (x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)) ≤
        x ⬝ᵥ ((B : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) ∧
      x ⬝ᵥ ((B : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) ≤
        Real.exp (thompsonDist A B) * (x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)) := by
  let SA : Matrix (Fin m) (Fin m) ℝ := posDefSqrt A
  let y : Fin m → ℝ := SA *ᵥ x
  have heig : ∀ i : Fin m,
      Real.exp (-thompsonDist A B) ≤ (relPosDef A B).2.1.eigenvalues i ∧
        (relPosDef A B).2.1.eigenvalues i ≤ Real.exp (thompsonDist A B) := by
    intro i
    have habs := abs_log_eigenvalue_le_thompsonDist A B i
    have hlog := abs_le.mp habs
    have hpos := (relPosDef A B).2.eigenvalues_pos i
    refine ⟨?_, ?_⟩
    · have h1 := Real.exp_le_exp.mpr hlog.1
      rwa [Real.exp_log hpos] at h1
    · have h2 := Real.exp_le_exp.mpr hlog.2
      rwa [Real.exp_log hpos] at h2
  have hray := dotProduct_mulVec_bounds_of_eigenvalues (relPosDef A B) heig y
  have hyy : y ⬝ᵥ y = x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) := by
    have hSAt : SAᵀ = SA := transpose_coe (posDefSqrt A)
    calc
      y ⬝ᵥ y = (SA *ᵥ x) ⬝ᵥ (SA *ᵥ x) := rfl
      _ = x ⬝ᵥ (SA *ᵥ (SA *ᵥ x)) := by
          rw [← hSAt, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hSAt]
      _ = x ⬝ᵥ ((SA * SA) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) := by rw [posDefSqrt_mul_self A]
  have hyMy : y ⬝ᵥ ((relPosDef A B : Matrix (Fin m) (Fin m) ℝ) *ᵥ y) =
      x ⬝ᵥ ((B : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) := by
    have hdet : IsUnit SA.det := (Matrix.isUnit_iff_isUnit_det SA).mp (posDefSqrt A).2.isUnit
    have hSAt : SAᵀ = SA := transpose_coe (posDefSqrt A)
    calc
      y ⬝ᵥ ((relPosDef A B : Matrix (Fin m) (Fin m) ℝ) *ᵥ y)
        = (SA *ᵥ x) ⬝ᵥ ((SA⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * SA⁻¹) *ᵥ (SA *ᵥ x)) := by
          simp only [y, relPosDef, coe_coneConv, coe_posDefSqrt_posDefInv, SA]
      _ = x ⬝ᵥ (SA *ᵥ ((SA⁻¹ * (B : Matrix (Fin m) (Fin m) ℝ) * SA⁻¹) *ᵥ (SA *ᵥ x))) := by
          rw [← hSAt, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hSAt]
      _ = x ⬝ᵥ ((SA * (SA⁻¹ * ((B : Matrix (Fin m) (Fin m) ℝ) * (SA⁻¹ * SA)))) *ᵥ x) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = x ⬝ᵥ ((B : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) := by
          rw [Matrix.nonsing_inv_mul SA hdet, Matrix.mul_one, ← Matrix.mul_assoc,
            Matrix.mul_nonsing_inv SA hdet, Matrix.one_mul]
  rwa [hyy, hyMy] at hray

/-- **Triangle inequality for the Thompson metric `d_T`**:
`d_T(A, C) ≤ d_T(A, B) + d_T(B, C)` for all `A, B, C ∈ 𝒫_m`. -/
theorem thompsonDist_triangle (A B C : TauCeti.PosDefMatrix m) :
    thompsonDist A C ≤ thompsonDist A B + thompsonDist B C := by
  rw [thompsonDist_def]
  have hle_nn : Finset.univ.sup (fun i : Fin m ↦
        Real.toNNReal |Real.log ((relPosDef A C).2.1.eigenvalues i)|) ≤
      Real.toNNReal (thompsonDist A B + thompsonDist B C) := by
    refine Finset.sup_le fun i _ ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (abs_nonneg _),
      Real.coe_toNNReal _ (add_nonneg (thompsonDist_nonneg A B) (thompsonDist_nonneg B C))]
    let v : Fin m → ℝ := ((relPosDef A C).2.1.eigenvectorBasis i).ofLp
    let x : Fin m → ℝ := (posDefSqrt (posDefInv A) : Matrix (Fin m) (Fin m) ℝ) *ᵥ v
    have hAB := quadForm_le_exp_thompsonDist A B x
    have hBC := quadForm_le_exp_thompsonDist B C x
    have hlo : Real.exp (-(thompsonDist A B + thompsonDist B C)) *
          (x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)) ≤
        x ⬝ᵥ ((C : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) := by
      calc
        Real.exp (-(thompsonDist A B + thompsonDist B C)) *
            (x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x))
          = Real.exp (-thompsonDist B C) *
              (Real.exp (-thompsonDist A B) * (x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x))) := by
            rw [neg_add, Real.exp_add]
            ring
        _ ≤ Real.exp (-thompsonDist B C) * (x ⬝ᵥ ((B : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)) := by
            exact mul_le_mul_of_nonneg_left hAB.1 (Real.exp_pos _).le
        _ ≤ x ⬝ᵥ ((C : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) := hBC.1
    have hhi : x ⬝ᵥ ((C : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) ≤
        Real.exp (thompsonDist A B + thompsonDist B C) *
          (x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)) := by
      calc
        x ⬝ᵥ ((C : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)
          ≤ Real.exp (thompsonDist B C) * (x ⬝ᵥ ((B : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)) := hBC.2
        _ ≤ Real.exp (thompsonDist B C) *
              (Real.exp (thompsonDist A B) * (x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x))) := by
            exact mul_le_mul_of_nonneg_left hAB.2 (Real.exp_pos _).le
        _ = Real.exp (thompsonDist A B + thompsonDist B C) *
              (x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)) := by
            rw [Real.exp_add]
            ring
    have hvv : v ⬝ᵥ v = 1 := by
      have hn : ‖((relPosDef A C).2.1.eigenvectorBasis i : EuclideanSpace ℝ (Fin m))‖ = 1 :=
        (relPosDef A C).2.1.eigenvectorBasis.orthonormal.1 i
      have hsq : v ⬝ᵥ v =
          ‖((relPosDef A C).2.1.eigenvectorBasis i : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [v, dotProduct, Real.norm_eq_abs, sq]
      rw [hsq, hn, one_pow]
    have hvMv : v ⬝ᵥ ((relPosDef A C : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) =
        (relPosDef A C).2.1.eigenvalues i := by
      have heq := (relPosDef A C).2.1.eigenvalues_eq i
      simpa [v, RCLike.re_to_real, star_trivial] using heq.symm
    have hxAx : x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) = v ⬝ᵥ v := by
      let SAinv : Matrix (Fin m) (Fin m) ℝ := posDefSqrt (posDefInv A)
      have hSAinvt : SAinvᵀ = SAinv := transpose_coe (posDefSqrt (posDefInv A))
      calc
        x ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)
          = (SAinv *ᵥ v) ⬝ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ (SAinv *ᵥ v)) := rfl
        _ = v ⬝ᵥ (SAinv *ᵥ ((A : Matrix (Fin m) (Fin m) ℝ) *ᵥ (SAinv *ᵥ v))) := by
            rw [← hSAinvt, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hSAinvt]
        _ = v ⬝ᵥ ((SAinv * (A : Matrix (Fin m) (Fin m) ℝ) * SAinv) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = v ⬝ᵥ v := by
            rw [posDefSqrt_posDefInv_sandwich A, Matrix.one_mulVec]
    have hxCx : x ⬝ᵥ ((C : Matrix (Fin m) (Fin m) ℝ) *ᵥ x) =
        v ⬝ᵥ ((relPosDef A C : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) := by
      let SAinv : Matrix (Fin m) (Fin m) ℝ := posDefSqrt (posDefInv A)
      have hSAinvt : SAinvᵀ = SAinv := transpose_coe (posDefSqrt (posDefInv A))
      calc
        x ⬝ᵥ ((C : Matrix (Fin m) (Fin m) ℝ) *ᵥ x)
          = (SAinv *ᵥ v) ⬝ᵥ ((C : Matrix (Fin m) (Fin m) ℝ) *ᵥ (SAinv *ᵥ v)) := rfl
        _ = v ⬝ᵥ (SAinv *ᵥ ((C : Matrix (Fin m) (Fin m) ℝ) *ᵥ (SAinv *ᵥ v))) := by
            rw [← hSAinvt, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hSAinvt]
        _ = v ⬝ᵥ ((relPosDef A C : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) := by
            simp only [relPosDef, coe_coneConv, SAinv, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hxAx, hvv, mul_one, hxCx, hvMv] at hlo hhi
    rw [abs_le]
    have hpos_i := (relPosDef A C).2.eigenvalues_pos i
    exact ⟨by simpa using Real.log_le_log (Real.exp_pos _) hlo,
      by simpa using Real.log_le_log hpos_i hhi⟩
  have hcoe := NNReal.coe_le_coe.mpr hle_nn
  rwa [Real.coe_toNNReal _ (add_nonneg (thompsonDist_nonneg A B) (thompsonDist_nonneg B C))] at hcoe

/-- **Left-translation invariance of `d_T`** (Remark 2.4 / Proposition 2.3):
`d_T(X ∘ A, X ∘ B) = d_T(A, B)`. -/
theorem thompsonDist_coneConv_left (X A B : TauCeti.PosDefMatrix m) :
    thompsonDist (coneConv X A) (coneConv X B) = thompsonDist A B := by
  have hXA : coneConv X A = glAction (posDefSqrtGL X) A := by
    apply posDefMatrix_ext
    simp only [coe_coneConv, coe_glAction, coe_posDefSqrtGL, transpose_coe]
  have hXB : coneConv X B = glAction (posDefSqrtGL X) B := by
    apply posDefMatrix_ext
    simp only [coe_coneConv, coe_glAction, coe_posDefSqrtGL, transpose_coe]
  rw [hXA, hXB]
  exact thompsonDist_glAction (posDefSqrtGL X) A B

private lemma continuous_finset_sup {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → NNReal) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup (fun i ↦ f i x)) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa only [Finset.sup_empty] using continuous_const
  | cons a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_cons_self a s)
    have hfs : Continuous (fun x ↦ s.sup (fun i ↦ f i x)) :=
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun x ↦ (Finset.cons a s ha).sup (fun i ↦ f i x)) =
        fun x ↦ max (f a x) (s.sup (fun i ↦ f i x)) := by
      funext x
      rw [Finset.sup_cons]
    rw [heq]
    exact hfa.max hfs

/-- Continuity of `thompsonDist` on `TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m`. -/
theorem continuous_thompsonDist :
    Continuous (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      thompsonDist p.1 p.2) := by
  have hinv_sqrt_eq (A : TauCeti.PosDefMatrix m) :
      (posDefSqrt (posDefInv A) : Matrix (Fin m) (Fin m) ℝ) =
        ((toMetricPosDef A).invSqrt : Matrix (Fin m) (Fin m) ℝ) := by
    let Q := toMetricPosDef A
    have hmul1 : ((Q.invSqrt : Matrix (Fin m) (Fin m) ℝ) *
        (Q.invSqrt : Matrix (Fin m) (Fin m) ℝ)) * (Q : Matrix (Fin m) (Fin m) ℝ) = 1 := by
      rw [← Matrix.PosDefMatrix.sqrt_mul_sqrt Q]
      calc
        (Q.invSqrt : Matrix (Fin m) (Fin m) ℝ) * (Q.invSqrt : Matrix (Fin m) (Fin m) ℝ) *
            ((Q.sqrt : Matrix (Fin m) (Fin m) ℝ) * (Q.sqrt : Matrix (Fin m) (Fin m) ℝ))
          = (Q.invSqrt : Matrix (Fin m) (Fin m) ℝ) *
              ((Q.invSqrt : Matrix (Fin m) (Fin m) ℝ) * (Q.sqrt : Matrix (Fin m) (Fin m) ℝ)) *
              (Q.sqrt : Matrix (Fin m) (Fin m) ℝ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.PosDefMatrix.invSqrt_mul_sqrt, Matrix.mul_one,
            Matrix.PosDefMatrix.invSqrt_mul_sqrt]
    have hsq : (Q.invSqrt : Matrix (Fin m) (Fin m) ℝ) *
        (Q.invSqrt : Matrix (Fin m) (Fin m) ℝ) = (posDefInv A : Matrix (Fin m) (Fin m) ℝ) := by
      rw [coe_posDefInv]
      exact (Matrix.inv_eq_left_inv hmul1).symm
    have huniq := posDefSqrt_unique (A := posDefInv A)
      (B := mkPosDef (Q.invSqrt : Matrix (Fin m) (Fin m) ℝ) Q.invSqrt.prop)
      (by simpa [coe_mkPosDef] using hsq)
    have hval := congrArg (fun M : TauCeti.PosDefMatrix m ↦ (M : Matrix (Fin m) (Fin m) ℝ))
      huniq.symm
    rw [coe_mkPosDef] at hval
    exact hval
  have hinv_cont : Continuous (fun A : TauCeti.PosDefMatrix m ↦
      (posDefSqrt (posDefInv A) : Matrix (Fin m) (Fin m) ℝ)) := by
    simp_rw [hinv_sqrt_eq]
    exact Matrix.PosDefMatrix.isEmbedding_coe.continuous.comp
      (Matrix.PosDefMatrix.continuous_invSqrt.comp continuous_toMetricPosDef)
  have hrel_cont : Continuous (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      (⟨(relPosDef p.1 p.2 : Matrix (Fin m) (Fin m) ℝ), (relPosDef p.1 p.2).2.1⟩ :
        {M : Matrix (Fin m) (Fin m) ℝ // M.IsHermitian})) := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
        (posDefSqrt (posDefInv p.1) : Matrix (Fin m) (Fin m) ℝ)) :=
      hinv_cont.comp continuous_fst
    have h2 : Continuous (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
        posDefVal p.2) :=
      continuous_posDefVal.comp continuous_snd
    have heq : (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
        (relPosDef p.1 p.2 : Matrix (Fin m) (Fin m) ℝ)) =
        fun p ↦ (posDefSqrt (posDefInv p.1) : Matrix (Fin m) (Fin m) ℝ) * posDefVal p.2 *
          (posDefSqrt (posDefInv p.1) : Matrix (Fin m) (Fin m) ℝ) := by
      ext p i j
      simp only [relPosDef, coe_coneConv]
      rfl
    rw [heq]
    exact (h1.mul h2).mul h1
  have heig_cont : Continuous (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      fun i : Fin (Fintype.card (Fin m)) ↦ (relPosDef p.1 p.2).2.1.eigenvalues₀ i) := by
    refine continuous_pi fun i ↦ ?_
    exact ((continuous_apply i).comp Matrix.continuous_eigenvalues₀).comp hrel_cont
  let f : Fin (Fintype.card (Fin m)) →
      (TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m) → NNReal :=
    fun i p ↦ Real.toNNReal |Real.log ((relPosDef p.1 p.2).2.1.eigenvalues₀ i)|
  have hf : ∀ i ∈ (Finset.univ : Finset (Fin (Fintype.card (Fin m)))), Continuous (f i) := by
    intro i _
    refine continuous_real_toNNReal.comp (Continuous.abs ?_)
    refine Continuous.log ((continuous_apply i).comp heig_cont) fun p ↦ ?_
    let eqv : Fin (Fintype.card (Fin m)) ≃ Fin m :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
    have heq : (relPosDef p.1 p.2).2.1.eigenvalues (eqv i) =
        (relPosDef p.1 p.2).2.1.eigenvalues₀ i :=
      (relPosDef p.1 p.2).2.1.eigenvalues_apply_equivOfCardEq i
    rw [← heq]
    exact ((relPosDef p.1 p.2).2.eigenvalues_pos (eqv i)).ne'
  have hsup_cont : Continuous (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      Finset.univ.sup fun i : Fin (Fintype.card (Fin m)) ↦ f i p) :=
    continuous_finset_sup Finset.univ f hf
  have hfun : (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦ thompsonDist p.1 p.2) =
      fun p ↦ ((Finset.univ.sup fun i : Fin (Fintype.card (Fin m)) ↦ f i p : NNReal) : ℝ) := by
    funext p
    exact thompsonDist_eq_sup_eigenvalues₀ p.1 p.2
  rw [hfun]
  exact NNReal.continuous_coe.comp hsup_cont

/-- Measurability of `thompsonDist`. -/
theorem measurable_thompsonDist :
    Measurable (fun p : TauCeti.PosDefMatrix m × TauCeti.PosDefMatrix m ↦
      thompsonDist p.1 p.2) :=
  continuous_thompsonDist.measurable

/-- Distributional left-translation invariance of `d_T` (`Remark 2.4` / `Proposition 2.3`):
`d_T(X ∘ A, X ∘ B) ≟ d_T(A, B)`. -/
theorem thompsonDist_coneConv_left_identDistrib {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A B X : Ω → TauCeti.PosDefMatrix m}
    (hA : Measurable A) (hB : Measurable B) :
    IdentDistrib (fun ω ↦ thompsonDist (coneConv (X ω) (A ω)) (coneConv (X ω) (B ω)))
      (fun ω ↦ thompsonDist (A ω) (B ω)) P P := by
  have heq : (fun ω ↦ thompsonDist (coneConv (X ω) (A ω)) (coneConv (X ω) (B ω))) =
      (fun ω ↦ thompsonDist (A ω) (B ω)) := by
    ext ω
    exact thompsonDist_coneConv_left (X ω) (A ω) (B ω)
  rw [heq]
  exact IdentDistrib.refl (measurable_thompsonDist.comp (hA.prodMk hB)).aemeasurable

/-- **Remark 2.4 (`log max` formula in terms of largest eigenvalues, line 319)**:
for `0 < m` and `A, B ∈ 𝒫_m`,
`d_T(A, B) = log max { λ_max(A^{-1/2} B A^{-1/2}), 1 / λ_min(A^{-1/2} B A^{-1/2}) }`. -/
theorem thompsonDist_eq_log_max_inv_min (hm : 0 < m) (A B : TauCeti.PosDefMatrix m) :
    thompsonDist A B =
      Real.log (max
        ((relPosDef A B).2.1.eigenvalues₀ ((⟨0, hm⟩ : Fin m).cast (Fintype.card_fin m).symm))
        (((relPosDef A B).2.1.eigenvalues₀
          ((⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).cast (Fintype.card_fin m).symm))⁻¹)) := by
  let M := relPosDef A B
  let lam : Fin (Fintype.card (Fin m)) → ℝ := M.2.1.eigenvalues₀
  let eqv : Fin (Fintype.card (Fin m)) ≃ Fin m :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  have hpos : ∀ i : Fin (Fintype.card (Fin m)), 0 < lam i := fun i ↦ by
    have heq : M.2.1.eigenvalues (eqv i) = lam i := M.2.1.eigenvalues_apply_equivOfCardEq i
    rw [← heq]
    exact M.2.eigenvalues_pos (eqv i)
  let i0 : Fin (Fintype.card (Fin m)) := (⟨0, hm⟩ : Fin m).cast (Fintype.card_fin m).symm
  let im : Fin (Fintype.card (Fin m)) :=
    (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).cast (Fintype.card_fin m).symm
  have hanti : Antitone lam := M.2.1.eigenvalues₀_antitone
  have hmax_pos : 0 < max (lam i0) (lam im)⁻¹ := lt_max_of_lt_left (hpos i0)
  have hbound : ∀ i : Fin (Fintype.card (Fin m)),
      |Real.log (lam i)| ≤ Real.log (max (lam i0) (lam im)⁻¹) := by
    intro i
    have hi_le : lam i ≤ lam i0 := hanti (show i0 ≤ i from Nat.zero_le i.val)
    have him_le : lam im ≤ lam i := by
      refine hanti ?_
      change i.val ≤ im.val
      have him_val : im.val = m - 1 := rfl
      rw [him_val]
      have hi_lt : i.val < m := by simpa [Fintype.card_fin] using i.isLt
      omega
    have hlog_hi : Real.log (lam i) ≤ Real.log (max (lam i0) (lam im)⁻¹) :=
      Real.log_le_log (hpos i) (hi_le.trans (le_max_left _ _))
    have hlog_lo : -Real.log (max (lam i0) (lam im)⁻¹) ≤ Real.log (lam i) := by
      rw [← Real.log_inv]
      refine Real.log_le_log (inv_pos.mpr hmax_pos) ?_
      have h1 : (max (lam i0) (lam im)⁻¹)⁻¹ ≤ ((lam im)⁻¹)⁻¹ :=
        inv_anti₀ (inv_pos.mpr (hpos im)) (le_max_right _ _)
      rw [inv_inv] at h1
      exact h1.trans him_le
    exact abs_le.mpr ⟨hlog_lo, hlog_hi⟩
  have hle : thompsonDist A B ≤ Real.log (max (lam i0) (lam im)⁻¹) := by
    rw [thompsonDist_eq_sup_eigenvalues₀]
    have hnonneg : 0 ≤ Real.log (max (lam i0) (lam im)⁻¹) := by
      have hle_im_i0 : lam im ≤ lam i0 := hanti (show i0 ≤ im from Nat.zero_le im.val)
      have h1 : (1 : ℝ) ≤ max (lam i0) (lam im)⁻¹ := by
        rcases le_or_gt (1 : ℝ) (lam i0) with h | h
        · exact h.trans (le_max_left _ _)
        · have him1 : lam im < 1 := hle_im_i0.trans_lt h
          exact (one_le_inv₀ (hpos im)).mpr him1.le |>.trans (le_max_right _ _)
      exact Real.log_nonneg h1
    have hnn : Finset.univ.sup (fun i : Fin (Fintype.card (Fin m)) ↦
          Real.toNNReal |Real.log (lam i)|) ≤
        Real.toNNReal (Real.log (max (lam i0) (lam im)⁻¹)) := by
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (abs_nonneg _),
        Real.coe_toNNReal _ hnonneg]
      exact hbound i
    have hcoe := NNReal.coe_le_coe.mpr hnn
    rwa [Real.coe_toNNReal _ hnonneg] at hcoe
  have hge : Real.log (max (lam i0) (lam im)⁻¹) ≤ thompsonDist A B := by
    have hle_nn (i : Fin (Fintype.card (Fin m))) : |Real.log (lam i)| ≤ thompsonDist A B := by
      rw [thompsonDist_eq_sup_eigenvalues₀, ← Real.coe_toNNReal _ (abs_nonneg _)]
      exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin (Fintype.card (Fin m)) ↦
        Real.toNNReal |Real.log (lam j)|) (Finset.mem_univ i))
    have h0 : Real.log (lam i0) ≤ thompsonDist A B := (le_abs_self _).trans (hle_nn i0)
    have hm' : Real.log (lam im)⁻¹ ≤ thompsonDist A B := by
      rw [Real.log_inv]
      exact (neg_le_abs _).trans (hle_nn im)
    rcases max_choice (lam i0) (lam im)⁻¹ with hmax | hmax
    · rwa [hmax]
    · rwa [hmax]
  exact le_antisymm hle hge

/-- **Remark 2.4 (`log max` formula, line 319)**: for `0 < m` and `A, B ∈ 𝒫_m`,
`d_T(A, B) = log max { λ_max(A^{-1/2} B A^{-1/2}), λ_max(B^{-1/2} A B^{-1/2}) }`. -/
theorem thompsonDist_eq_log_max (hm : 0 < m) (A B : TauCeti.PosDefMatrix m) :
    thompsonDist A B =
      Real.log (max
        ((relPosDef A B).2.1.eigenvalues₀ ((⟨0, hm⟩ : Fin m).cast (Fintype.card_fin m).symm))
        ((relPosDef B A).2.1.eigenvalues₀ ((⟨0, hm⟩ : Fin m).cast (Fintype.card_fin m).symm))) := by
  obtain ⟨k, hk⟩ := exists_orthConj_relPosDef_symm A B
  let i0 : Fin (Fintype.card (Fin m)) := (⟨0, hm⟩ : Fin m).cast (Fintype.card_fin m).symm
  let im : Fin (Fintype.card (Fin m)) :=
    (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).cast (Fintype.card_fin m).symm
  have hmax : (relPosDef B A).2.1.eigenvalues₀ i0 = ((relPosDef A B).2.1.eigenvalues₀ im)⁻¹ := by
    have h0 := congrFun (eigenvalues₀_congr_posDef hk) i0
    rw [h0, eigenvalues₀_orthConj, eigenvalues₀_posDefInv]
    have hrev : Fin.rev i0 = im := by
      ext
      simp [i0, im, Fin.rev, Fintype.card_fin]
    rw [hrev]
  rw [show ((⟨0, hm⟩ : Fin m).cast (Fintype.card_fin m).symm) = i0 from rfl, hmax]
  exact thompsonDist_eq_log_max_inv_min hm A B

end Papers.arxiv_2206_10138
