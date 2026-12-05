module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaclav Skala, "Solution of Linear Systems
   of Equations Ax=b and Ax=0 using Unifying Approach with Geometric Algebra: Outer Product
   Application and Angular Conditionality", arXiv:2212.12297 (v1),
   https://arxiv.org/abs/2212.12297. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2212_12297.OuterProductLinearSystems

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Geometric Transformations, Barycentric Coordinates, and Plücker Coordinates

Formalization of Sections 6 and 7 (2D/3D intersections and joins, barycentric coordinates, and
Plücker coordinates) of `arXiv:2212.12297v1`:
- Linear transformation laws for the 3D cross product and the $n$-ary outer product
  $(\mathbf{M}\mathbf{a}_1) \wedge \dots \wedge (\mathbf{M}\mathbf{a}_n) =
  \det(\mathbf{M})(\mathbf{M}^{-1})^T (\mathbf{a}_1 \wedge \dots \wedge \mathbf{a}_n)$,
  including a compiling counterexample to Eq. (22)'s $\det(\mathbf{M})^{n-1}$ exponent for
  $n \ne 2$ (Section 6, Eqs. (20)–(22)).
- Primal and dual bilinear/tensor product transformations $(\mathbf{R}\mathbf{a}) \otimes
  (\mathbf{S}\mathbf{b})$ (Section 6, Eqs. (23)–(26)).
- 2D line intersection and point join in $\mathbb{P}^2 / E^2$ via cross product, and 3D 3-plane
  intersection and 3-point plane join in $\mathbb{P}^3 / E^3$ via 3-ary outer product (Section 7).
- Homogeneous barycentric coordinates $\boldsymbol{\mu} = \boldsymbol{\xi} \wedge \boldsymbol{\eta}
  \wedge \boldsymbol{\omega}$, $\lambda_i = -\mu_i / \mu_w$ in $E^2$ (Section 7, Eqs. (31)–(33)).
- Plücker coordinates $\mathbf{L} = \mathbf{x}_1 \mathbf{x}_2^T - \mathbf{x}_2 \mathbf{x}_1^T$,
  the Grassmann orthogonality $\boldsymbol{\omega} \cdot \mathbf{v} = 0$, and the parametric
  3D line equation
  $\mathbf{q}(t) = \frac{\boldsymbol{\omega}\times\mathbf{v}}{\|\boldsymbol{\omega}\|^2} +
  t\boldsymbol{\omega}$ (Section 7, Eqs. (34)–(36)).

## Main declarations
- `Papers.«arxiv-2212.12297».crossProduct_map_mulVec`,
  `Papers.«arxiv-2212.12297».crossProduct_map_mulVec_inv`,
  `Papers.«arxiv-2212.12297».crossProduct_specialOrthogonal`: 3D cross-product matrix
  transformation laws (Section 6, Eqs. (20)–(21)).
- `Papers.«arxiv-2212.12297».mulVec_transpose_extCross_map`,
  `Papers.«arxiv-2212.12297».extCross_map_mulVec_inv`,
  `Papers.«arxiv-2212.12297».errata_crossProduct_En_counterexample`: general $n$-ary outer-product
  transformation law and explicit disproof of Eq. (22)'s $\det(\mathbf{M})^{n-1}$ factor.
- `Papers.«arxiv-2212.12297».vecMulVec_mulVec`,
  `Papers.«arxiv-2212.12297».vecMulVec_mulVec_entry_primal`,
  `Papers.«arxiv-2212.12297».vecMulVec_mulVec_entry_dual`,
  `Papers.«arxiv-2212.12297».geomProd_mulVec_dual`: primal and dual tensor/geometric product
  transformations (Section 6, Eqs. (23)–(26)).
- `Papers.«arxiv-2212.12297».line2D_intersection_incident`,
  `Papers.«arxiv-2212.12297».line2D_intersection_euclid`,
  `Papers.«arxiv-2212.12297».line2D_join_incident`,
  `Papers.«arxiv-2212.12297».plane3D_intersection_incident`,
  `Papers.«arxiv-2212.12297».plane3D_intersection_euclid`,
  `Papers.«arxiv-2212.12297».plane3D_join_incident`: 2D and 3D projective duality examples.
- `Papers.«arxiv-2212.12297».barycentricOuterHomog`,
  `Papers.«arxiv-2212.12297».barycentricOuter`,
  `Papers.«arxiv-2212.12297».barycentricOuter_reproduces`: homogeneous barycentric coordinates via
  outer product (Eqs. (31)–(33)).
- `Papers.«arxiv-2212.12297».pluckerMatrix`,
  `Papers.«arxiv-2212.12297».pluckerDirection`,
  `Papers.«arxiv-2212.12297».pluckerMoment`,
  `Papers.«arxiv-2212.12297».plucker_grassmann_orth`,
  `Papers.«arxiv-2212.12297».pluckerLineParam`,
  `Papers.«arxiv-2212.12297».pluckerLineParam_passes_through`: Plücker coordinates and parametric
  line reconstruction (Eqs. (34)–(36)).

## Source correspondence
- Section 6 (`\label{Eq:cross-product-E3}`, `\label{Eq:cross-product-En}`,
  `\label{Eq:Transform-2}`, Eqs. (20)–(26)): `crossProduct_map_mulVec`,
  `crossProduct_map_mulVec_inv`, `crossProduct_specialOrthogonal`,
  `mulVec_transpose_extCross_map`, `extCross_map_mulVec_inv`,
  `errata_crossProduct_En_counterexample`, `vecMulVec_mulVec`,
  `vecMulVec_mulVec_entry_primal`, `vecMulVec_mulVec_entry_dual`, `geomProd_mulVec_dual`.
- Section 7 (Eqs. (27)–(36)): `line2D_intersection_incident`,
  `line2D_intersection_euclid`, `line2D_join_incident`, `plane3D_intersection_incident`,
  `plane3D_intersection_euclid`, `plane3D_join_incident`, `barycentricOuterHomog`,
  `barycentricOuter`, `barycentricOuter_reproduces`, `pluckerMatrix`, `pluckerDirection`,
  `pluckerMoment`, `plucker_grassmann_orth`, `pluckerLineParam`,
  `pluckerLineParam_passes_through`.
-/

@[expose] public section

namespace Papers.arxiv_2212_12297

open Matrix

section GeometricTransformations

/-- Adjugate covariance of the 3D cross product for any $3 \times 3$ matrix `M` over a commutative
ring: $(\mathbf{M}\mathbf{a}) \times (\mathbf{M}\mathbf{b}) = \mathrm{adj}(\mathbf{M})^T
(\mathbf{a} \times \mathbf{b})$. -/
theorem crossProduct_map_mulVec {R : Type*} [CommRing R]
    (M : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3 → R) :
    crossProduct (M.mulVec a) (M.mulVec b) = M.adjugateᵀ.mulVec (crossProduct a b) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.adjugate_fin_three] <;>
    ring

/-- Invertible 3D cross-product transformation law (Section 6, Eq. (20)):
$(\mathbf{M}\mathbf{a}) \times (\mathbf{M}\mathbf{b}) = \det(\mathbf{M}) (\mathbf{M}^{-1})^T
(\mathbf{a} \times \mathbf{b})$. -/
theorem crossProduct_map_mulVec_inv {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} (hdet : M.det ≠ 0) (a b : Fin 3 → K) :
    crossProduct (M.mulVec a) (M.mulVec b) = M.det • (M⁻¹)ᵀ.mulVec (crossProduct a b) := by
  have hadj : M.adjugate = M.det • M⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hdet, one_smul]
  rw [crossProduct_map_mulVec, hadj, Matrix.transpose_smul, Matrix.smul_mulVec]

/-- Special orthogonal invariance of the 3D cross product (Section 6, Eq. (21)):
if $\mathbf{Q}^T \mathbf{Q} = 1$ and $\det(\mathbf{Q}) = 1$,
then $(\mathbf{Q}\mathbf{a}) \times (\mathbf{Q}\mathbf{b}) = \mathbf{Q}(\mathbf{a} \times
\mathbf{b})$. -/
theorem crossProduct_specialOrthogonal {R : Type*} [CommRing R]
    {Q : Matrix (Fin 3) (Fin 3) R} (horth : Qᵀ * Q = 1) (hdet : Q.det = 1) (a b : Fin 3 → R) :
    crossProduct (Q.mulVec a) (Q.mulVec b) = Q.mulVec (crossProduct a b) := by
  rw [crossProduct_map_mulVec]
  have hadj : Q.adjugateᵀ = Q := by
    have h1 : Q.adjugate = Qᵀ := by
      calc
        Q.adjugate = Q.adjugate * 1 := (Matrix.mul_one _).symm
        _ = Q.adjugate * (Q * Qᵀ) := by
          rw [mul_eq_one_comm.mp horth]
        _ = (Q.adjugate * Q) * Qᵀ := (Matrix.mul_assoc _ _ _).symm
        _ = (Q.det • (1 : Matrix (Fin 3) (Fin 3) R)) * Qᵀ := by rw [Matrix.adjugate_mul]
        _ = Qᵀ := by simp [hdet]
    rw [h1, Matrix.transpose_transpose]
  rw [hadj]

/-- Fundamental transpose-pairing identity for the $n$-ary outer product under an $(n + 1) \times
(n + 1)$ linear map `M`:
$\mathbf{M}^T \, \mathrm{extCross}(\mathbf{D}\mathbf{M}^T) = \det(\mathbf{M}) \,
\mathrm{extCross}(\mathbf{D})$. -/
theorem mulVec_transpose_extCross_map {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (D : Matrix (Fin n) (Fin (n + 1)) R) :
    Mᵀ.mulVec (extCross (fun i => M.mulVec (D i))) = M.det • extCross D := by
  have hrow : (fun i => M.mulVec (D i)) = D * Mᵀ := by
    ext i j
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]
  rw [hrow]
  ext j
  have hdot :
      (Pi.single j (1 : R)) ⬝ᵥ (Mᵀ.mulVec (extCross (D * Mᵀ))) =
        (M.mulVec (Pi.single j 1)) ⬝ᵥ extCross (D * Mᵀ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hsingle : (Pi.single j (1 : R)) ⬝ᵥ (Mᵀ.mulVec (extCross (D * Mᵀ))) =
      (Mᵀ.mulVec (extCross (D * Mᵀ))) j := by
    simp [dotProduct, Pi.single_apply]
  rw [← hsingle, hdot, dotProduct_extCross]
  have hcons :
      Matrix.of (Matrix.vecCons (M.mulVec (Pi.single j 1)) (D * Mᵀ)) =
        (Matrix.of (Matrix.vecCons (Pi.single j 1) D)) * Mᵀ := by
    ext r c
    refine Fin.cases ?_ (fun i => ?_) r
    · simp [Matrix.mul_apply, Pi.single_apply]
    · change (D * Mᵀ) i c = ∑ j_1, D i j_1 * M c j_1
      simp [Matrix.mul_apply]
  rw [hcons, Matrix.det_mul, Matrix.det_transpose, ← dotProduct_extCross]
  simp [dotProduct, Pi.single_apply, mul_comm]

/-- Sharp repaired $n$-ary outer-product transformation law (Section 6, Eq. (22)):
for any invertible $(n + 1) \times (n + 1)$ matrix `M`,
$(\mathbf{M}\mathbf{a}_1) \wedge \dots \wedge (\mathbf{M}\mathbf{a}_n) =
\det(\mathbf{M}) (\mathbf{M}^{-1})^T (\mathbf{a}_1 \wedge \dots \wedge \mathbf{a}_n)$
(with exponent $1$, not $n - 1$, on $\det(\mathbf{M})$). -/
theorem extCross_map_mulVec_inv {K : Type*} [Field K] {n : ℕ}
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hdet : M.det ≠ 0)
    (D : Matrix (Fin n) (Fin (n + 1)) K) :
    extCross (fun i => M.mulVec (D i)) = M.det • (M⁻¹)ᵀ.mulVec (extCross D) := by
  have htr_det : Mᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have h := congrArg (fun v => (Mᵀ)⁻¹.mulVec v) (mulVec_transpose_extCross_map M D)
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr htr_det),
    Matrix.one_mulVec, Matrix.mulVec_smul, ← Matrix.transpose_nonsing_inv] at h
  exact h

/-- Compiling counterexample to Equation (22) (`\label{Eq:cross-product-En}`) for
$n = 3$ in $\mathbb{R}^4$ with $\mathbf{M} = 2 I_4$ and standard basis vectors
$\mathbf{e}_0, \mathbf{e}_1, \mathbf{e}_2$: the left-hand side equals $(0, 0, 0, -8)$ while the
paper's $\det(\mathbf{M})^{n-1} (\mathbf{M}^{-1})^T (\mathbf{a}_1 \wedge \mathbf{a}_2 \wedge
\mathbf{a}_3)$ formula yields $(0, 0, 0, -128)$. -/
theorem errata_crossProduct_En_counterexample :
    let n : ℕ := 3
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)
    let D : Matrix (Fin n) (Fin (n + 1)) ℝ :=
      ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1]
    extCross (fun i => M.mulVec (D i)) ≠ (M.det ^ (n - 1)) • (M⁻¹)ᵀ.mulVec (extCross D) := by
  intro n M D heq
  dsimp only [n, M, D] at heq
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = 16 := by
    simp
    norm_num
  have hdet_ne : ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det ≠ 0 := by rw [hdet]; norm_num
  have htrue := extCross_map_mulVec_inv hdet_ne
    (![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] : Matrix (Fin 3) (Fin 4) ℝ)
  rw [htrue] at heq
  have hMinv : ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h3 := congr_fun heq 3
  rw [hdet, hMinv] at h3
  have h3' : (16 : ℝ) = 16 ^ 2 ∨
      extCross (![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] : Matrix (Fin 3) (Fin 4) ℝ) 3 =
        0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four] using h3
  rcases h3' with h16 | h3'
  · norm_num at h16
  · change (-1 : ℝ) ^ (3 : ℕ) *
        ((Matrix.of ![Pi.single 0 1, Pi.single 1 1, Pi.single 2 1] :
          Matrix (Fin 3) (Fin 4) ℝ).submatrix id (3 : Fin 4).succAbove).det = 0 at h3'
    simp [Matrix.det_fin_three, Fin.succAbove] at h3'

/-- Matrix covariance of the rank-1 tensor product (Section 6, Eq. (25)):
$(\mathbf{R}\mathbf{a}) \otimes (\mathbf{S}\mathbf{b}) = \mathbf{R} (\mathbf{a} \otimes
\mathbf{b}) \mathbf{S}^T$. -/
theorem vecMulVec_mulVec {R : Type*} [CommRing R] {m n k l : ℕ}
    (L : Matrix (Fin m) (Fin n) R) (S : Matrix (Fin k) (Fin l) R)
    (a : Fin n → R) (b : Fin l → R) :
    Matrix.vecMulVec (L.mulVec a) (S.mulVec b) = L * Matrix.vecMulVec a b * Sᵀ := by
  ext i j
  simp only [Matrix.vecMulVec, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

/-- Primal entrywise identity for $(\mathbf{R}\mathbf{a}) \otimes (\mathbf{S}\mathbf{b})$
(Section 6, Eq. (25)):
$\big((\mathbf{R}\mathbf{a}) \otimes (\mathbf{S}\mathbf{b})\big)_{ij} =
\mathbf{a}^T (\mathbf{r}_i \otimes \mathbf{s}_j) \mathbf{b}$. -/
theorem vecMulVec_mulVec_entry_primal {R : Type*} [CommRing R] {m n : ℕ}
    (L S : Matrix (Fin m) (Fin n) R) (a b : Fin n → R) (i j : Fin m) :
    Matrix.vecMulVec (L.mulVec a) (S.mulVec b) i j =
      a ⬝ᵥ ((Matrix.vecMulVec (L i) (S j)).mulVec b) := by
  simp only [Matrix.vecMulVec, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

/-- Dual entrywise identity for $(\mathbf{R}\mathbf{a}) \otimes (\mathbf{S}\mathbf{b})$
(Section 6, Eq. (26), `\label{Eq:Transform-2}`):
$\big((\mathbf{R}\mathbf{a}) \otimes (\mathbf{S}\mathbf{b})\big)_{ij} =
\mathbf{r}_i^T (\mathbf{a} \otimes \mathbf{b}) \mathbf{s}_j$. -/
theorem vecMulVec_mulVec_entry_dual {R : Type*} [CommRing R] {m n : ℕ}
    (L S : Matrix (Fin m) (Fin n) R) (a b : Fin n → R) (i j : Fin m) :
    Matrix.vecMulVec (L.mulVec a) (S.mulVec b) i j =
      (L i) ⬝ᵥ ((Matrix.vecMulVec a b).mulVec (S j)) := by
  simp only [Matrix.vecMulVec, Matrix.mulVec, Matrix.of_apply, dotProduct, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

/-- Dual Clifford geometric product representation for transformed vectors (Section 6, Eq. (26)):
$(\mathbf{R}\mathbf{a})(\mathbf{S}\mathbf{b}) = \sum_{i,j} \big(\mathbf{r}_i^T (\mathbf{a}
\otimes \mathbf{b}) \mathbf{s}_j\big) \, \mathbf{e}_i \mathbf{e}_j$. -/
theorem geomProd_mulVec_dual {R : Type*} [CommRing R] {n : ℕ}
    (L S : Matrix (Fin n) (Fin n) R) (a b : Fin n → R) :
    gaVec (L.mulVec a) * gaVec (S.mulVec b) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((L i) ⬝ᵥ ((Matrix.vecMulVec a b).mulVec (S j))) • (gaBasis R i * gaBasis R j) := by
  rw [geomProd_eq_sum_vecMulVec_basis]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [vecMulVec_mulVec_entry_dual]

end GeometricTransformations

section ProjectiveExamples2D3D

/-- Intersection of two lines `p₁ p₂ : Fin 3 → R` in $\mathbb{P}^2$ via $\mathbf{x} =
\mathbf{p}_1 \times \mathbf{p}_2$ is incident to both lines (Section 7). -/
theorem line2D_intersection_incident {R : Type*} [CommRing R] (p₁ p₂ : Fin 3 → R) :
    projIncident p₁ (crossProduct p₁ p₂) ∧ projIncident p₂ (crossProduct p₁ p₂) :=
  ⟨dot_self_cross p₁ p₂, dot_cross_self p₁ p₂⟩

/-- Euclidean intersection of two non-parallel lines `p₁, p₂` in $E^2$: when $(p_1 \times p_2)_2 \ne
0$, `X = homogToEuclid (crossProduct p₁ p₂)` satisfies both line equations $a_i X_0 + b_i X_1 + c_i
= 0$ (Section 7). -/
theorem line2D_intersection_euclid {K : Type*} [Field K] {p₁ p₂ : Fin 3 → K}
    (hw : crossProduct p₁ p₂ 2 ≠ 0) :
    let X := homogToEuclid (crossProduct p₁ p₂)
    (p₁ 0 * X 0 + p₁ 1 * X 1 + p₁ 2 = 0) ∧ (p₂ 0 * X 0 + p₂ 1 * X 1 + p₂ 2 = 0) := by
  intro X
  have h1 : p₁ ⬝ᵥ crossProduct p₁ p₂ = 0 := dot_self_cross p₁ p₂
  have h2 : p₂ ⬝ᵥ crossProduct p₁ p₂ = 0 := dot_cross_self p₁ p₂
  simp only [vec3_dotProduct] at h1 h2
  constructor
  · have hdiv : (p₁ 0 * crossProduct p₁ p₂ 0 + p₁ 1 * crossProduct p₁ p₂ 1 +
        p₁ 2 * crossProduct p₁ p₂ 2) / crossProduct p₁ p₂ 2 = 0 := by rw [h1, zero_div]
    convert hdiv using 1
    simp only [X, homogToEuclid_apply]
    field_simp [hw]
    change (p₁ 0 * crossProduct p₁ p₂ 0 + p₁ 1 * crossProduct p₁ p₂ 1 +
        crossProduct p₁ p₂ 2 * p₁ 2) * crossProduct p₁ p₂ 2 =
      crossProduct p₁ p₂ 2 *
        (p₁ 0 * crossProduct p₁ p₂ 0 + p₁ 1 * crossProduct p₁ p₂ 1 + p₁ 2 * crossProduct p₁ p₂ 2)
    ring
  · have hdiv : (p₂ 0 * crossProduct p₁ p₂ 0 + p₂ 1 * crossProduct p₁ p₂ 1 +
        p₂ 2 * crossProduct p₁ p₂ 2) / crossProduct p₁ p₂ 2 = 0 := by rw [h2, zero_div]
    convert hdiv using 1
    simp only [X, homogToEuclid_apply]
    field_simp [hw]
    change (p₂ 0 * crossProduct p₁ p₂ 0 + p₂ 1 * crossProduct p₁ p₂ 1 +
        crossProduct p₁ p₂ 2 * p₂ 2) * crossProduct p₁ p₂ 2 =
      crossProduct p₁ p₂ 2 *
        (p₂ 0 * crossProduct p₁ p₂ 0 + p₂ 1 * crossProduct p₁ p₂ 1 + p₂ 2 * crossProduct p₁ p₂ 2)
    ring

/-- Dual join of two points `x₁ x₂ : Fin 3 → R` in $\mathbb{P}^2$ via $\mathbf{p} =
\mathbf{x}_1 \times \mathbf{x}_2$ is incident to both points (Section 7). -/
theorem line2D_join_incident {R : Type*} [CommRing R] (x₁ x₂ : Fin 3 → R) :
    projIncident (crossProduct x₁ x₂) x₁ ∧ projIncident (crossProduct x₁ x₂) x₂ := by
  rw [projIncident_comm _ x₁, projIncident_comm _ x₂]
  exact ⟨dot_self_cross x₁ x₂, dot_cross_self x₁ x₂⟩

/-- Intersection of three planes `ρ₁ ρ₂ ρ₃ : Fin 4 → R` in $\mathbb{P}^3$ via $\mathbf{x} =
\mathrm{extCross}![\rho_1, \rho_2, \rho_3]$ is incident to all three planes (Section 7). -/
theorem plane3D_intersection_incident {R : Type*} [CommRing R] (ρ₁ ρ₂ ρ₃ : Fin 4 → R) :
    let x := extCross ![ρ₁, ρ₂, ρ₃]
    projIncident ρ₁ x ∧ projIncident ρ₂ x ∧ projIncident ρ₃ x := by
  intro x
  have horth := mulVec_extCross_eq_zero ![ρ₁, ρ₂, ρ₃]
  refine ⟨congr_fun horth 0, congr_fun horth 1, congr_fun horth 2⟩

/-- Euclidean intersection of three planes in $E^3$: when $(x)_3 \ne 0$, `X = homogToEuclid x`
satisfies all three plane equations $a_i X_0 + b_i X_1 + c_i X_2 + d_i = 0$ (Section 7). -/
theorem plane3D_intersection_euclid {K : Type*} [Field K] {ρ₁ ρ₂ ρ₃ : Fin 4 → K}
    (hw : extCross ![ρ₁, ρ₂, ρ₃] 3 ≠ 0) :
    let X := homogToEuclid (extCross ![ρ₁, ρ₂, ρ₃])
    (ρ₁ 0 * X 0 + ρ₁ 1 * X 1 + ρ₁ 2 * X 2 + ρ₁ 3 = 0) ∧
    (ρ₂ 0 * X 0 + ρ₂ 1 * X 1 + ρ₂ 2 * X 2 + ρ₂ 3 = 0) ∧
    (ρ₃ 0 * X 0 + ρ₃ 1 * X 1 + ρ₃ 2 * X 2 + ρ₃ 3 = 0) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := plane3D_intersection_incident ρ₁ ρ₂ ρ₃
  simp only [projIncident_def, dotProduct] at h1 h2 h3
  rw [Fin.sum_univ_four] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · have hdiv : (ρ₁ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₁ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
        ρ₁ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + ρ₁ 3 * extCross ![ρ₁, ρ₂, ρ₃] 3) /
        extCross ![ρ₁, ρ₂, ρ₃] 3 = 0 := by rw [h1, zero_div]
    convert hdiv using 1
    simp only [X, homogToEuclid_apply]
    field_simp [hw]
    change (ρ₁ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₁ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
        ρ₁ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + extCross ![ρ₁, ρ₂, ρ₃] 3 * ρ₁ 3) *
        extCross ![ρ₁, ρ₂, ρ₃] 3 =
      extCross ![ρ₁, ρ₂, ρ₃] 3 *
        (ρ₁ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₁ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
         ρ₁ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + ρ₁ 3 * extCross ![ρ₁, ρ₂, ρ₃] 3)
    ring
  · have hdiv : (ρ₂ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₂ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
        ρ₂ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + ρ₂ 3 * extCross ![ρ₁, ρ₂, ρ₃] 3) /
        extCross ![ρ₁, ρ₂, ρ₃] 3 = 0 := by rw [h2, zero_div]
    convert hdiv using 1
    simp only [X, homogToEuclid_apply]
    field_simp [hw]
    change (ρ₂ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₂ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
        ρ₂ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + extCross ![ρ₁, ρ₂, ρ₃] 3 * ρ₂ 3) *
        extCross ![ρ₁, ρ₂, ρ₃] 3 =
      extCross ![ρ₁, ρ₂, ρ₃] 3 *
        (ρ₂ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₂ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
         ρ₂ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + ρ₂ 3 * extCross ![ρ₁, ρ₂, ρ₃] 3)
    ring
  · have hdiv : (ρ₃ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₃ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
        ρ₃ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + ρ₃ 3 * extCross ![ρ₁, ρ₂, ρ₃] 3) /
        extCross ![ρ₁, ρ₂, ρ₃] 3 = 0 := by rw [h3, zero_div]
    convert hdiv using 1
    simp only [X, homogToEuclid_apply]
    field_simp [hw]
    change (ρ₃ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₃ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
        ρ₃ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + extCross ![ρ₁, ρ₂, ρ₃] 3 * ρ₃ 3) *
        extCross ![ρ₁, ρ₂, ρ₃] 3 =
      extCross ![ρ₁, ρ₂, ρ₃] 3 *
        (ρ₃ 0 * extCross ![ρ₁, ρ₂, ρ₃] 0 + ρ₃ 1 * extCross ![ρ₁, ρ₂, ρ₃] 1 +
         ρ₃ 2 * extCross ![ρ₁, ρ₂, ρ₃] 2 + ρ₃ 3 * extCross ![ρ₁, ρ₂, ρ₃] 3)
    ring

/-- Dual plane passing through three points `x₁ x₂ x₃ : Fin 4 → R` in $\mathbb{P}^3$ via
$\boldsymbol{\rho} = \mathrm{extCross}![x_1, x_2, x_3]$ is incident to all three points
(Section 7). -/
theorem plane3D_join_incident {R : Type*} [CommRing R] (x₁ x₂ x₃ : Fin 4 → R) :
    let ρ := extCross ![x₁, x₂, x₃]
    projIncident ρ x₁ ∧ projIncident ρ x₂ ∧ projIncident ρ x₃ := by
  intro ρ
  rw [projIncident_comm ρ x₁, projIncident_comm ρ x₂, projIncident_comm ρ x₃]
  exact plane3D_intersection_incident x₁ x₂ x₃

end ProjectiveExamples2D3D

section BarycentricOuter

/-- Homogeneous barycentric coordinate 4-vector $\boldsymbol{\mu} = \boldsymbol{\xi} \wedge
\boldsymbol{\eta} \wedge \boldsymbol{\omega}$ of a point `x = [x, y : w]` with respect to three
vertices `x₁, x₂, x₃ : Fin 3 → R` in $\mathbb{P}^2$ (Section 7, Eqs. (31)–(32)). -/
def barycentricOuterHomog {R : Type*} [CommRing R] (x₁ x₂ x₃ x : Fin 3 → R) : Fin 4 → R :=
  extCross ![ ![x₁ 0, x₂ 0, x₃ 0, x 0], ![x₁ 1, x₂ 1, x₃ 1, x 1], ![x₁ 2, x₂ 2, x₃ 2, x 2] ]

/-- Component evaluation of `barycentricOuterHomog`. -/
@[simp]
theorem barycentricOuterHomog_apply {R : Type*} [CommRing R] (x₁ x₂ x₃ x : Fin 3 → R)
    (j : Fin 4) :
    barycentricOuterHomog x₁ x₂ x₃ x j =
      extCross
        ![ ![x₁ 0, x₂ 0, x₃ 0, x 0], ![x₁ 1, x₂ 1, x₃ 1, x 1], ![x₁ 2, x₂ 2, x₃ 2, x 2] ] j :=
  rfl

/-- Euclidean barycentric coordinates $\boldsymbol{\lambda} = (-\mu_1 / \mu_w, -\mu_2 / \mu_w,
-\mu_3 / \mu_w)$ in $E^2$ (Section 7, Eq. (33)). -/
def barycentricOuter {K : Type*} [Field K] (x₁ x₂ x₃ x : Fin 3 → K) : Fin 3 → K :=
  let μ := barycentricOuterHomog x₁ x₂ x₃ x
  fun i => -(μ i.castSucc / μ 3)

/-- Component evaluation of `barycentricOuter`. -/
@[simp]
theorem barycentricOuter_apply {K : Type*} [Field K] (x₁ x₂ x₃ x : Fin 3 → K) (i : Fin 3) :
    barycentricOuter x₁ x₂ x₃ x i =
      -(barycentricOuterHomog x₁ x₂ x₃ x i.castSucc / barycentricOuterHomog x₁ x₂ x₃ x 3) :=
  rfl

/-- Correctness of outer-product barycentric coordinates (Section 7, Eqs. (31)–(33)):
whenever $\mu_w \ne 0$, the weights $\lambda_i = -\mu_i / \mu_w$ reproduce the homogeneous query
point $\lambda_0 \mathbf{x}_1 + \lambda_1 \mathbf{x}_2 + \lambda_2 \mathbf{x}_3 = \mathbf{x}$
(and in particular $\lambda_0 + \lambda_1 + \lambda_2 = 1$ when $w_1 = w_2 = w_3 = w = 1$). -/
theorem barycentricOuter_reproduces {K : Type*} [Field K] {x₁ x₂ x₃ x : Fin 3 → K}
    (hw : barycentricOuterHomog x₁ x₂ x₃ x 3 ≠ 0) :
    let lam := barycentricOuter x₁ x₂ x₃ x
    lam 0 • x₁ + lam 1 • x₂ + lam 2 • x₃ = x := by
  intro lam
  have horth := mulVec_extCross_eq_zero
    ![ ![x₁ 0, x₂ 0, x₃ 0, x 0], ![x₁ 1, x₂ 1, x₃ 1, x 1], ![x₁ 2, x₂ 2, x₃ 2, x 2] ]
  ext j
  fin_cases j
  · have h0 := congr_fun horth 0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
    rw [Fin.sum_univ_four] at h0
    change x₁ 0 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
      x₂ 0 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
      x₃ 0 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
      x 0 * barycentricOuterHomog x₁ x₂ x₃ x 3 = 0 at h0
    have hdiv : -(x₁ 0 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
        x₂ 0 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
        x₃ 0 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
        x 0 * barycentricOuterHomog x₁ x₂ x₃ x 3) /
        barycentricOuterHomog x₁ x₂ x₃ x 3 = 0 := by rw [h0, neg_zero, zero_div]
    rw [← sub_eq_zero]
    convert hdiv using 1
    simp only [lam, barycentricOuter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hw]
    change -(barycentricOuterHomog x₁ x₂ x₃ x 0 * x₁ 0) +
        -(barycentricOuterHomog x₁ x₂ x₃ x 1 * x₂ 0) +
        -(barycentricOuterHomog x₁ x₂ x₃ x 2 * x₃ 0) -
        barycentricOuterHomog x₁ x₂ x₃ x 3 * x 0 =
      -(x₁ 0 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
        x₂ 0 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
        x₃ 0 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
        barycentricOuterHomog x₁ x₂ x₃ x 3 * x 0)
    ring
  · have h1 := congr_fun horth 1
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h1
    rw [Fin.sum_univ_four] at h1
    change x₁ 1 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
      x₂ 1 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
      x₃ 1 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
      x 1 * barycentricOuterHomog x₁ x₂ x₃ x 3 = 0 at h1
    have hdiv : -(x₁ 1 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
        x₂ 1 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
        x₃ 1 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
        x 1 * barycentricOuterHomog x₁ x₂ x₃ x 3) /
        barycentricOuterHomog x₁ x₂ x₃ x 3 = 0 := by rw [h1, neg_zero, zero_div]
    rw [← sub_eq_zero]
    convert hdiv using 1
    simp only [lam, barycentricOuter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hw]
    change -(barycentricOuterHomog x₁ x₂ x₃ x 0 * x₁ 1) +
        -(barycentricOuterHomog x₁ x₂ x₃ x 1 * x₂ 1) +
        -(barycentricOuterHomog x₁ x₂ x₃ x 2 * x₃ 1) -
        barycentricOuterHomog x₁ x₂ x₃ x 3 * x 1 =
      -(x₁ 1 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
        x₂ 1 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
        x₃ 1 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
        barycentricOuterHomog x₁ x₂ x₃ x 3 * x 1)
    ring
  · have h2 := congr_fun horth 2
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h2
    rw [Fin.sum_univ_four] at h2
    change x₁ 2 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
      x₂ 2 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
      x₃ 2 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
      x 2 * barycentricOuterHomog x₁ x₂ x₃ x 3 = 0 at h2
    have hdiv : -(x₁ 2 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
        x₂ 2 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
        x₃ 2 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
        x 2 * barycentricOuterHomog x₁ x₂ x₃ x 3) /
        barycentricOuterHomog x₁ x₂ x₃ x 3 = 0 := by rw [h2, neg_zero, zero_div]
    rw [← sub_eq_zero]
    convert hdiv using 1
    simp only [lam, barycentricOuter, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hw]
    change -(barycentricOuterHomog x₁ x₂ x₃ x 0 * x₁ 2) +
        -(barycentricOuterHomog x₁ x₂ x₃ x 1 * x₂ 2) +
        -(barycentricOuterHomog x₁ x₂ x₃ x 2 * x₃ 2) -
        barycentricOuterHomog x₁ x₂ x₃ x 3 * x 2 =
      -(x₁ 2 * barycentricOuterHomog x₁ x₂ x₃ x 0 +
        x₂ 2 * barycentricOuterHomog x₁ x₂ x₃ x 1 +
        x₃ 2 * barycentricOuterHomog x₁ x₂ x₃ x 2 +
        barycentricOuterHomog x₁ x₂ x₃ x 3 * x 2)
    ring

end BarycentricOuter

section PluckerCoordinates

/-- Skew-symmetric $4 \times 4$ Plücker matrix $\mathbf{L} = \mathbf{x}_1 \mathbf{x}_2^T -
\mathbf{x}_2 \mathbf{x}_1^T$ of two homogeneous points (or planes) in $\mathbb{P}^3$
(Section 7, Eqs. (34)–(36)). -/
def pluckerMatrix {R : Type*} [CommRing R] (x₁ x₂ : Fin 4 → R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.vecMulVec x₁ x₂ - Matrix.vecMulVec x₂ x₁

/-- Entry evaluation of `pluckerMatrix`. -/
@[simp]
theorem pluckerMatrix_apply {R : Type*} [CommRing R] (x₁ x₂ : Fin 4 → R) (i j : Fin 4) :
    pluckerMatrix x₁ x₂ i j = x₁ i * x₂ j - x₂ i * x₁ j := rfl

/-- Direction vector $\boldsymbol{\omega} = [l_{41}, l_{42}, l_{43}]^T$ extracted from the
Plücker matrix $\mathbf{L}$ (Section 7, Eq. (34)). -/
def pluckerDirection {R : Type*} [CommRing R] (x₁ x₂ : Fin 4 → R) : Fin 3 → R :=
  ![pluckerMatrix x₁ x₂ 3 0, pluckerMatrix x₁ x₂ 3 1, pluckerMatrix x₁ x₂ 3 2]

/-- Component evaluation of `pluckerDirection`. -/
@[simp]
theorem pluckerDirection_apply {R : Type*} [CommRing R] (x₁ x₂ : Fin 4 → R) :
    pluckerDirection x₁ x₂ =
      ![pluckerMatrix x₁ x₂ 3 0, pluckerMatrix x₁ x₂ 3 1, pluckerMatrix x₁ x₂ 3 2] := rfl

/-- Moment vector $\mathbf{v} = [l_{23}, l_{31}, l_{12}]^T$ extracted from the Plücker matrix
$\mathbf{L}$ (Section 7, Eq. (34)). -/
def pluckerMoment {R : Type*} [CommRing R] (x₁ x₂ : Fin 4 → R) : Fin 3 → R :=
  ![pluckerMatrix x₁ x₂ 1 2, pluckerMatrix x₁ x₂ 2 0, pluckerMatrix x₁ x₂ 0 1]

/-- Component evaluation of `pluckerMoment`. -/
@[simp]
theorem pluckerMoment_apply {R : Type*} [CommRing R] (x₁ x₂ : Fin 4 → R) :
    pluckerMoment x₁ x₂ =
      ![pluckerMatrix x₁ x₂ 1 2, pluckerMatrix x₁ x₂ 2 0, pluckerMatrix x₁ x₂ 0 1] := rfl

/-- Plücker–Grassmann quadratic relation: $\boldsymbol{\omega} \cdot \mathbf{v} = 0$ for every
join/meet Plücker matrix $\mathbf{L} = \mathbf{x}_1 \mathbf{x}_2^T - \mathbf{x}_2 \mathbf{x}_1^T$
(Section 7). -/
theorem plucker_grassmann_orth {R : Type*} [CommRing R] (x₁ x₂ : Fin 4 → R) :
    pluckerDirection x₁ x₂ ⬝ᵥ pluckerMoment x₁ x₂ = 0 := by
  simp [pluckerDirection, pluckerMoment, pluckerMatrix, Matrix.vecMulVec]
  ring

/-- Parametric 3D line reconstruction $\mathbf{q}(t) = \frac{\boldsymbol{\omega} \times
\mathbf{v}}{\|\boldsymbol{\omega}\|^2} + t\,\boldsymbol{\omega}$ from Plücker vectors
$(\boldsymbol{\omega}, \mathbf{v})$ (Section 7, Eq. (34)). -/
def pluckerLineParam {K : Type*} [Field K] (x₁ x₂ : Fin 4 → K) (t : K) : Fin 3 → K :=
  let ω := pluckerDirection x₁ x₂
  let v := pluckerMoment x₁ x₂
  (ω ⬝ᵥ ω)⁻¹ • crossProduct ω v + t • ω

/-- For two homogeneous points `x₁, x₂ : Fin 4 → K` with `x₁ 3 ≠ 0`, `x₂ 3 ≠ 0`, and non-null
direction norm $\boldsymbol{\omega} \cdot \boldsymbol{\omega} \ne 0$, the parametric Plücker
line `pluckerLineParam x₁ x₂ t` lies on the Euclidean affine line through `P₁ = homogToEuclid x₁`
and `P₂ = homogToEuclid x₂`, passing through `P₁` and `P₂` at explicit parameter values
(Section 7, Eq. (34)). -/
theorem pluckerLineParam_passes_through {K : Type*} [Field K] {x₁ x₂ : Fin 4 → K}
    (hw₁ : x₁ 3 ≠ 0) (hw₂ : x₂ 3 ≠ 0)
    (hω : pluckerDirection x₁ x₂ ⬝ᵥ pluckerDirection x₁ x₂ ≠ 0) :
    let P₁ := homogToEuclid x₁
    let P₂ := homogToEuclid x₂
    let ω := pluckerDirection x₁ x₂
    pluckerLineParam x₁ x₂ ((ω ⬝ᵥ P₁) / (ω ⬝ᵥ ω)) = P₁ ∧
    pluckerLineParam x₁ x₂ ((ω ⬝ᵥ P₂) / (ω ⬝ᵥ ω)) = P₂ := by
  intro P₁ P₂ ω
  have hω_eq : ω = (x₁ 3 * x₂ 3) • (P₂ - P₁) := by
    ext i
    fin_cases i <;>
      simp [ω, P₁, P₂, pluckerMatrix, Matrix.vecMulVec, homogToEuclid_apply] <;>
      field_simp [hw₁, hw₂]
  have hv_eq : pluckerMoment x₁ x₂ = (x₁ 3 * x₂ 3) • crossProduct P₁ P₂ := by
    ext i
    fin_cases i <;>
      simp [P₁, P₂, pluckerMoment, pluckerMatrix, Matrix.vecMulVec, cross_apply,
        homogToEuclid_apply] <;>
      field_simp [hw₁, hw₂]
  have hcross_sub : crossProduct P₁ (P₂ - P₁) = crossProduct P₁ P₂ := by
    rw [map_sub, cross_self, sub_zero]
  have hv_alt : pluckerMoment x₁ x₂ = crossProduct P₁ ω := by
    rw [hv_eq, hω_eq, map_smul, hcross_sub]
  have htriple : crossProduct ω (pluckerMoment x₁ x₂) = (ω ⬝ᵥ ω) • P₁ - (ω ⬝ᵥ P₁) • ω := by
    rw [hv_alt, cross_cross_eq_smul_sub_smul']
    simp [dotProduct_comm]
  have hq_formula (t : K) :
      pluckerLineParam x₁ x₂ t = P₁ + (t - (ω ⬝ᵥ P₁) / (ω ⬝ᵥ ω)) • ω := by
    dsimp only [pluckerLineParam]
    change (ω ⬝ᵥ ω)⁻¹ • crossProduct ω (pluckerMoment x₁ x₂) + t • ω =
      P₁ + (t - (ω ⬝ᵥ P₁) / (ω ⬝ᵥ ω)) • ω
    rw [htriple, smul_sub, smul_smul, inv_mul_cancel₀ hω, one_smul, smul_smul,
      div_eq_inv_mul, sub_smul]
    abel
  refine ⟨?_, ?_⟩
  · rw [hq_formula, sub_self, zero_smul, add_zero]
  · rw [hq_formula]
    have hdp_ne : (P₂ - P₁) ⬝ᵥ (P₂ - P₁) ≠ 0 := by
      intro h0
      apply hω
      change ω ⬝ᵥ ω = 0
      rw [hω_eq, smul_dotProduct, dotProduct_smul, h0]
      simp
    have hdiff : (ω ⬝ᵥ P₂) / (ω ⬝ᵥ ω) - (ω ⬝ᵥ P₁) / (ω ⬝ᵥ ω) = (x₁ 3 * x₂ 3)⁻¹ := by
      have hsub : ω ⬝ᵥ P₂ - ω ⬝ᵥ P₁ = ω ⬝ᵥ (P₂ - P₁) := (dotProduct_sub ω P₂ P₁).symm
      rw [← sub_div, hsub, hω_eq, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      field_simp [hw₁, hw₂, hdp_ne]
    rw [hdiff, hω_eq, smul_smul, inv_mul_cancel₀ (mul_ne_zero hw₁ hw₂), one_smul, add_sub_cancel]

end PluckerCoordinates

end Papers.arxiv_2212_12297
