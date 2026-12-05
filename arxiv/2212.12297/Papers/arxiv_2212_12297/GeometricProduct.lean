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

public import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Projective Coordinates and Euclidean Geometric Algebra

Formalization of Sections 2 and 3 of `arXiv:2212.12297v1`:
- Projective extension of Euclidean space $E^n$ via homogeneous coordinates $[x_1,\dots,x_n : x_w]$
  and conversion maps between $E^n$ and $P^n$ (`Projectivization K (Fin (n + 1) → K)`).
- Euclidean Clifford / geometric algebra `euclideanClifford R n` equipped with the standard sum-of-
  squares quadratic form `euclideanQuadForm R n`.
- Decomposition of the geometric product $\mathbf{a}\mathbf{b} = \mathbf{a}\cdot\mathbf{b} +
  \mathbf{a}\wedge\mathbf{b}$, vector inverse $\mathbf{a}^{-1} = \mathbf{a} / \|\mathbf{a}\|^2$,
  orthonormal basis anticommutation, and $E^3$ pseudoscalar / cross-product relations.
- Tensor product $\mathbf{a} \otimes \mathbf{b} = \mathrm{vecMulVec}\ \mathbf{a}\ \mathbf{b}$,
  trace-inner product identity, projective homogeneous inner and outer product scaling, and the
  skew-symmetric projective matrix $\tilde{\mathbf{a}}\otimes\tilde{\mathbf{b}} -
  (\tilde{\mathbf{a}}\otimes\tilde{\mathbf{b}})^T$.

## Main declarations
- `Papers.«arxiv-2212.12297».euclidToHomog`, `Papers.«arxiv-2212.12297».homogToEuclid`,
  `Papers.«arxiv-2212.12297».homogToProj`: conversion between Euclidean and homogeneous/projective
  coordinates (Section 2, Eqs. (1)–(2)).
- `Papers.«arxiv-2212.12297».euclideanQuadForm`, `Papers.«arxiv-2212.12297».euclideanClifford`,
  `Papers.«arxiv-2212.12297».gaVec`, `Papers.«arxiv-2212.12297».gaInner`,
  `Papers.«arxiv-2212.12297».gaWedge`, `Papers.«arxiv-2212.12297».gaVecInv`: Euclidean geometric
  algebra operations (Section 3, Eqs. (3)–(7)).
- `Papers.«arxiv-2212.12297».geomProd_eq_inner_add_wedge`,
  `Papers.«arxiv-2212.12297».gaVec_mul_gaVecInv`,
  `Papers.«arxiv-2212.12297».gaBasis_mul_self`,
  `Papers.«arxiv-2212.12297».gaBasis_anticomm`,
  `Papers.«arxiv-2212.12297».gaWedge3_eq_crossProduct_mul_pseudoscalar`: geometric product
  decomposition, inverse, orthonormal basis laws, and $E^3$ cross-product bridge.
- `Papers.«arxiv-2212.12297».trace_vecMulVec_eq_dotProduct`,
  `Papers.«arxiv-2212.12297».projInner_eq_div`,
  `Papers.«arxiv-2212.12297».projWedge_eq_div`,
  `Papers.«arxiv-2212.12297».skewTensorProj_castSucc_castSucc`,
  `Papers.«arxiv-2212.12297».skewTensorProj_castSucc_last`: tensor representation and projective
  skew-symmetric block decomposition (Section 3, Eqs. (9)–(17)).

## Source correspondence
- Section 2 (`\label{fig:Projective-space}`, Eqs. (1)–(2)): `euclidToHomog`, `homogToEuclid`,
  `homogToEuclid_euclidToHomog`, `homogToEuclid_smul`, `homogToProj`.
- Section 3 (`\label{geometric-product}`, `\label{Eq:Tensor-product}`,
  `\label{Eq:Tensor-product-proj}`, Eqs. (3)–(17)): `euclideanQuadForm`, `euclideanClifford`,
  `gaVec`, `gaInner`, `gaWedge`, `gaVecInv`, `geomProd_eq_inner_add_wedge`,
  `gaVec_mul_gaVecInv`, `gaBasis_mul_self`, `gaBasis_anticomm`, `gaPseudoscalar3`,
  `gaPseudoscalar3_sq`, `gaWedge3_eq_crossProduct_mul_pseudoscalar`,
  `trace_vecMulVec_eq_dotProduct`, `geomProd_eq_sum_vecMulVec_basis`, `projInner_eq_div`,
  `projWedge_eq_div`, `skewTensorProj_castSucc_castSucc`, `skewTensorProj_castSucc_last`.
-/

@[expose] public section

namespace Papers.arxiv_2212_12297

open Matrix
open scoped LinearAlgebra.Projectivization

section ProjectiveCoordinates

/-- Embed a Euclidean vector `X : Fin n → R` into homogeneous coordinates `[X₁, …, Xₙ : 1]` in
`Fin (n + 1) → R`. -/
def euclidToHomog {R : Type*} [One R] {n : ℕ} (X : Fin n → R) : Fin (n + 1) → R :=
  Fin.snoc X 1

/-- Definitional unfolding of `euclidToHomog`. -/
theorem euclidToHomog_def {R : Type*} [One R] {n : ℕ} (X : Fin n → R) :
    euclidToHomog X = Fin.snoc X 1 := rfl

/-- Euclidean coordinates of `euclidToHomog X` at `i.castSucc`. -/
@[simp]
theorem euclidToHomog_castSucc {R : Type*} [One R] {n : ℕ}
    (X : Fin n → R) (i : Fin n) :
    euclidToHomog X i.castSucc = X i := by
  simp [euclidToHomog]

/-- Homogeneous scaling coordinate of `euclidToHomog X` at `Fin.last n`. -/
@[simp]
theorem euclidToHomog_last {R : Type*} [One R] {n : ℕ} (X : Fin n → R) :
    euclidToHomog X (Fin.last n) = 1 := by
  simp [euclidToHomog]

/-- `euclidToHomog X` is always nonzero over a nontrivial ring. -/
theorem euclidToHomog_ne_zero {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ}
    (X : Fin n → R) :
    euclidToHomog X ≠ 0 := by
  intro h
  have h1 := congr_fun h (Fin.last n)
  simp at h1

/-- Convert homogeneous coordinates `x = [x₁, …, xₙ : x_w]` in `Fin (n + 1) → K` to Euclidean
coordinates `Xᵢ = xᵢ / x_w` (`i : Fin n`). -/
def homogToEuclid {K : Type*} [DivisionRing K] {n : ℕ} (x : Fin (n + 1) → K) : Fin n → K :=
  fun i => x i.castSucc / x (Fin.last n)

/-- Definitional unfolding of `homogToEuclid`. -/
theorem homogToEuclid_def {K : Type*} [DivisionRing K] {n : ℕ} (x : Fin (n + 1) → K) :
    homogToEuclid x = fun i => x i.castSucc / x (Fin.last n) := rfl

/-- Evaluation of `homogToEuclid x` at index `i`. -/
@[simp]
theorem homogToEuclid_apply {K : Type*} [DivisionRing K] {n : ℕ}
    (x : Fin (n + 1) → K) (i : Fin n) :
    homogToEuclid x i = x i.castSucc / x (Fin.last n) := rfl

/-- Converting Euclidean coordinates to homogeneous coordinates and back recovers the original
point (`homogToEuclid (euclidToHomog X) = X`). -/
@[simp]
theorem homogToEuclid_euclidToHomog {K : Type*} [DivisionRing K] {n : ℕ} (X : Fin n → K) :
    homogToEuclid (euclidToHomog X) = X := by
  ext i
  simp

/-- Nonzero left scaling of homogeneous coordinates preserves the represented Euclidean point. -/
theorem homogToEuclid_smul {K : Type*} [Field K] {n : ℕ} {c : K} (hc : c ≠ 0)
    (x : Fin (n + 1) → K) :
    homogToEuclid (c • x) = homogToEuclid x := by
  ext i
  simp [mul_div_mul_left _ _ hc]

/-- Map a nonzero homogeneous coordinate vector in `Fin (n + 1) → K` to the projective space
`ℙ K (Fin (n + 1) → K)`. -/
def homogToProj {K : Type*} [DivisionRing K] {n : ℕ} (x : Fin (n + 1) → K) (hx : x ≠ 0) :
    ℙ K (Fin (n + 1) → K) :=
  Projectivization.mk K x hx

/-- Two nonzero homogeneous vectors with `x_w ≠ 0` and `y_w ≠ 0` represent the same projective point
if and only if they project to the same Euclidean point. -/
theorem homogToProj_eq_iff_homogToEuclid_eq {K : Type*} [Field K] {n : ℕ}
    {x y : Fin (n + 1) → K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxw : x (Fin.last n) ≠ 0) (hyw : y (Fin.last n) ≠ 0) :
    homogToProj x hx = homogToProj y hy ↔ homogToEuclid x = homogToEuclid y := by
  rw [homogToProj, homogToProj, Projectivization.mk_eq_mk_iff']
  constructor
  · rintro ⟨a, rfl⟩
    have ha : a ≠ 0 := by
      intro ha0
      apply hx
      ext i
      simp [ha0]
    exact homogToEuclid_smul ha y
  · intro h
    refine ⟨x (Fin.last n) / y (Fin.last n), ?_⟩
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [div_mul_cancel₀ _ hyw]
    · have hj := congr_fun h j
      simp only [homogToEuclid_apply] at hj
      simp only [Pi.smul_apply, smul_eq_mul]
      calc
        (x (Fin.last n) / y (Fin.last n)) * y j.castSucc
            = x (Fin.last n) * (y j.castSucc / y (Fin.last n)) := by ring
        _ = x (Fin.last n) * (x j.castSucc / x (Fin.last n)) := by rw [hj]
        _ = x j.castSucc := mul_div_cancel₀ _ hxw

end ProjectiveCoordinates

section EuclideanClifford

/-- The standard Euclidean quadratic form $Q(v) = \sum_{i=1}^n v_i^2$ on `Fin n → R`. -/
noncomputable def euclideanQuadForm (R : Type*) [CommRing R] (n : ℕ) :
    QuadraticForm R (Fin n → R) :=
  ∑ i : Fin n, QuadraticMap.proj i i

/-- Value of `euclideanQuadForm R n` at a vector `v : Fin n → R`, equal to `v ⬝ᵥ v`. -/
@[simp]
theorem euclideanQuadForm_apply {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    euclideanQuadForm R n v = v ⬝ᵥ v := by
  simp [euclideanQuadForm, dotProduct]

/-- The geometric (Clifford) algebra $G(E^n) = \mathrm{Cl}(Q)$ of the standard Euclidean quadratic
form on `Fin n → R`. -/
abbrev euclideanClifford (R : Type*) [CommRing R] (n : ℕ) : Type _ :=
  CliffordAlgebra (euclideanQuadForm R n)

/-- Canonical embedding of a vector `a : Fin n → R` into `euclideanClifford R n`. -/
noncomputable def gaVec {R : Type*} [CommRing R] {n : ℕ} :
    (Fin n → R) →ₗ[R] euclideanClifford R n :=
  CliffordAlgebra.ι (euclideanQuadForm R n)

/-- Definitional unfolding of `gaVec`. -/
theorem gaVec_def {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    gaVec a = CliffordAlgebra.ι (euclideanQuadForm R n) a := rfl

/-- The square of `gaVec a` in `euclideanClifford R n` equals `algebraMap R _ (a ⬝ᵥ a)`. -/
@[simp]
theorem gaVec_mul_self {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    gaVec a * gaVec a = algebraMap R (euclideanClifford R n) (a ⬝ᵥ a) := by
  rw [gaVec_def, CliffordAlgebra.ι_sq_scalar, euclideanQuadForm_apply]

/-- The inner (dot) product embedded in `euclideanClifford R n` as
$\mathbf{a} \cdot \mathbf{b} = \mathrm{algebraMap}(\mathbf{a} \cdot \mathbf{b})$. -/
noncomputable def gaInner {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    euclideanClifford R n :=
  algebraMap R (euclideanClifford R n) (a ⬝ᵥ b)

/-- Definitional unfolding of `gaInner`. -/
theorem gaInner_def {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    gaInner a b = algebraMap R (euclideanClifford R n) (a ⬝ᵥ b) := rfl

/-- The outer (wedge) product $\mathbf{a} \wedge \mathbf{b} = \frac{1}{2}(\mathbf{a}\mathbf{b} -
\mathbf{b}\mathbf{a})$ in `euclideanClifford R n`. -/
noncomputable def gaWedge {R : Type*} [CommRing R] [Invertible (2 : R)] {n : ℕ}
    (a b : Fin n → R) : euclideanClifford R n :=
  (⅟ (2 : R)) • (gaVec a * gaVec b - gaVec b * gaVec a)

/-- Definitional unfolding of `gaWedge`. -/
theorem gaWedge_def {R : Type*} [CommRing R] [Invertible (2 : R)] {n : ℕ}
    (a b : Fin n → R) :
    gaWedge a b = (⅟ (2 : R)) • (gaVec a * gaVec b - gaVec b * gaVec a) := rfl

/-- Anticommutativity of the geometric product of two vectors:
$\mathbf{a}\mathbf{b} + \mathbf{b}\mathbf{a} = 2 (\mathbf{a} \cdot \mathbf{b})$. -/
theorem gaVec_mul_add_mul {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    gaVec a * gaVec b + gaVec b * gaVec a = (2 : R) • gaInner a b := by
  have hsum := gaVec_mul_self (a + b)
  rw [map_add, add_mul, mul_add, mul_add, gaVec_mul_self, gaVec_mul_self] at hsum
  have hdot : (a + b) ⬝ᵥ (a + b) = a ⬝ᵥ a + b ⬝ᵥ b + 2 * (a ⬝ᵥ b) := by
    simp only [dotProduct, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib,
      mul_comm (b _), two_mul]
    ring
  rw [hdot, map_add, map_add, map_mul, map_ofNat] at hsum
  have hcancel :
      algebraMap R (euclideanClifford R n) (a ⬝ᵥ a) +
        (gaVec a * gaVec b + (gaVec b * gaVec a +
          algebraMap R (euclideanClifford R n) (b ⬝ᵥ b))) =
      algebraMap R (euclideanClifford R n) (a ⬝ᵥ a) +
        (2 * algebraMap R (euclideanClifford R n) (a ⬝ᵥ b) +
          algebraMap R (euclideanClifford R n) (b ⬝ᵥ b)) := by
    calc
      algebraMap R (euclideanClifford R n) (a ⬝ᵥ a) +
          (gaVec a * gaVec b + (gaVec b * gaVec a +
            algebraMap R (euclideanClifford R n) (b ⬝ᵥ b)))
          = (algebraMap R (euclideanClifford R n) (a ⬝ᵥ a) + gaVec a * gaVec b) +
              (gaVec b * gaVec a + algebraMap R (euclideanClifford R n) (b ⬝ᵥ b)) := by
            abel
      _ = algebraMap R (euclideanClifford R n) (a ⬝ᵥ a) +
            algebraMap R (euclideanClifford R n) (b ⬝ᵥ b) +
            2 * algebraMap R (euclideanClifford R n) (a ⬝ᵥ b) := hsum
      _ = algebraMap R (euclideanClifford R n) (a ⬝ᵥ a) +
            (2 * algebraMap R (euclideanClifford R n) (a ⬝ᵥ b) +
              algebraMap R (euclideanClifford R n) (b ⬝ᵥ b)) := by
            abel
  have h1 := add_left_cancel hcancel
  have h2 : gaVec a * gaVec b + gaVec b * gaVec a =
      2 * algebraMap R (euclideanClifford R n) (a ⬝ᵥ b) := by
    calc
      gaVec a * gaVec b + gaVec b * gaVec a
          = (gaVec a * gaVec b + gaVec b * gaVec a +
              algebraMap R (euclideanClifford R n) (b ⬝ᵥ b)) -
            algebraMap R (euclideanClifford R n) (b ⬝ᵥ b) := by abel
      _ = (gaVec a * gaVec b + (gaVec b * gaVec a +
              algebraMap R (euclideanClifford R n) (b ⬝ᵥ b))) -
            algebraMap R (euclideanClifford R n) (b ⬝ᵥ b) := by abel
      _ = (2 * algebraMap R (euclideanClifford R n) (a ⬝ᵥ b) +
              algebraMap R (euclideanClifford R n) (b ⬝ᵥ b)) -
            algebraMap R (euclideanClifford R n) (b ⬝ᵥ b) := by rw [h1]
      _ = 2 * algebraMap R (euclideanClifford R n) (a ⬝ᵥ b) := by abel
  rw [h2, gaInner_def, Algebra.smul_def, map_ofNat]

/-- Symmetrized geometric product formula:
$\mathbf{a} \cdot \mathbf{b} = \frac{1}{2}(\mathbf{a}\mathbf{b} + \mathbf{b}\mathbf{a})$. -/
theorem gaInner_eq_half_mul_add {R : Type*} [CommRing R] [Invertible (2 : R)] {n : ℕ}
    (a b : Fin n → R) :
    gaInner a b = (⅟ (2 : R)) • (gaVec a * gaVec b + gaVec b * gaVec a) := by
  rw [gaVec_mul_add_mul, smul_smul, invOf_mul_self, one_smul]

/-- Fundamental geometric product decomposition (Eq. (3)):
$\mathbf{a}\mathbf{b} = \mathbf{a} \cdot \mathbf{b} + \mathbf{a} \wedge \mathbf{b}$. -/
theorem geomProd_eq_inner_add_wedge {R : Type*} [CommRing R] [Invertible (2 : R)] {n : ℕ}
    (a b : Fin n → R) :
    gaVec a * gaVec b = gaInner a b + gaWedge a b := by
  rw [gaInner_eq_half_mul_add, gaWedge_def, ← smul_add]
  have h : (gaVec a * gaVec b + gaVec b * gaVec a) + (gaVec a * gaVec b - gaVec b * gaVec a) =
      (2 : R) • (gaVec a * gaVec b) := by
    rw [two_smul]
    abel
  rw [h, smul_smul, invOf_mul_self, one_smul]

/-- Anti-symmetry of the outer product: $\mathbf{a} \wedge \mathbf{b} = -\mathbf{b} \wedge
\mathbf{a}$. -/
theorem gaWedge_anticomm {R : Type*} [CommRing R] [Invertible (2 : R)] {n : ℕ}
    (a b : Fin n → R) :
    gaWedge a b = -gaWedge b a := by
  simp only [gaWedge_def, ← smul_neg, neg_sub]

/-- The outer product of a vector with itself vanishes: $\mathbf{a} \wedge \mathbf{a} = 0$. -/
@[simp]
theorem gaWedge_self {R : Type*} [CommRing R] [Invertible (2 : R)] {n : ℕ} (a : Fin n → R) :
    gaWedge a a = 0 := by
  simp only [gaWedge_def, sub_self, smul_zero]

/-- Vector inverse in Euclidean geometric algebra: $\mathbf{a}^{-1} = \mathbf{a} / \|\mathbf{a}\|^2$
for `a : Fin n → K` over a field `K`. -/
noncomputable def gaVecInv {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) :
    euclideanClifford K n :=
  (a ⬝ᵥ a)⁻¹ • gaVec a

/-- Definitional unfolding of `gaVecInv`. -/
theorem gaVecInv_def {K : Type*} [Field K] {n : ℕ} (a : Fin n → K) :
    gaVecInv a = (a ⬝ᵥ a)⁻¹ • gaVec a := rfl

/-- Right inverse identity $\mathbf{a}\mathbf{a}^{-1} = 1$ whenever $\|\mathbf{a}\|^2 \ne 0$. -/
theorem gaVec_mul_gaVecInv {K : Type*} [Field K] {n : ℕ} {a : Fin n → K} (ha : a ⬝ᵥ a ≠ 0) :
    gaVec a * gaVecInv a = 1 := by
  rw [gaVecInv_def, mul_smul_comm, gaVec_mul_self, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ ha, map_one]

/-- Left inverse identity $\mathbf{a}^{-1}\mathbf{a} = 1$ whenever $\|\mathbf{a}\|^2 \ne 0$. -/
theorem gaVecInv_mul_gaVec {K : Type*} [Field K] {n : ℕ} {a : Fin n → K} (ha : a ⬝ᵥ a ≠ 0) :
    gaVecInv a * gaVec a = 1 := by
  rw [gaVecInv_def, smul_mul_assoc, gaVec_mul_self, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ ha, map_one]

/-- The $i$-th standard orthonormal basis vector $\mathbf{e}_i$ in `euclideanClifford R n`. -/
noncomputable def gaBasis (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    euclideanClifford R n :=
  gaVec (Pi.single i 1)

/-- Definitional unfolding of `gaBasis`. -/
theorem gaBasis_def (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    gaBasis R i = gaVec (Pi.single i 1) := rfl

/-- Orthonormal basis square relation $\mathbf{e}_i^2 = 1$ (Eq. (5)). -/
@[simp]
theorem gaBasis_mul_self (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) :
    gaBasis R i * gaBasis R i = 1 := by
  rw [gaBasis_def, gaVec_mul_self]
  have hdot : (Pi.single i (1 : R)) ⬝ᵥ (Pi.single i (1 : R)) = 1 := by
    simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hdot, map_one]

/-- Orthonormal basis anticommutation $\mathbf{e}_i \mathbf{e}_j = -\mathbf{e}_j \mathbf{e}_i$
for $i \ne j$ (Eq. (5)). -/
theorem gaBasis_anticomm {R : Type*} [CommRing R] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    gaBasis R i * gaBasis R j = -gaBasis R j * gaBasis R i := by
  have h := gaVec_mul_add_mul (Pi.single i (1 : R)) (Pi.single j (1 : R))
  have hdot : (Pi.single i (1 : R)) ⬝ᵥ (Pi.single j (1 : R)) = 0 := by
    rw [dotProduct_single, Pi.single_eq_of_ne hij.symm, zero_mul]
  simpa [gaBasis_def, hdot, gaInner_def, add_eq_zero_iff_eq_neg, neg_mul] using h

/-- Coordinate expansion of `gaVec a` in the standard basis $\mathbf{e}_i$. -/
theorem gaVec_eq_sum_gaBasis {R : Type*} [CommRing R] {n : ℕ} (a : Fin n → R) :
    gaVec a = ∑ i : Fin n, a i • gaBasis R i := by
  have ha : a = ∑ i : Fin n, a i • Pi.single i (1 : R) := by
    ext j
    simp [Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, gaBasis_def]

/-- Bilinear expansion of the geometric product $\mathbf{a}\mathbf{b} = \sum_{i,j} a_i b_j
\mathbf{e}_i \mathbf{e}_j$ (Eq. (7)). -/
theorem geomProd_eq_sum_basis {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    gaVec a * gaVec b = ∑ i : Fin n, ∑ j : Fin n, (a i * b j) • (gaBasis R i * gaBasis R j) := by
  rw [gaVec_eq_sum_gaBasis a, gaVec_eq_sum_gaBasis b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm]

/-- The pseudoscalar $I = \mathbf{e}_0 \mathbf{e}_1 \mathbf{e}_2$ in $E^3$. -/
noncomputable def gaPseudoscalar3 (R : Type*) [CommRing R] : euclideanClifford R 3 :=
  gaBasis R 0 * gaBasis R 1 * gaBasis R 2

/-- The square of the $E^3$ pseudoscalar satisfies $I^2 = -1$. -/
@[simp]
theorem gaPseudoscalar3_sq (R : Type*) [CommRing R] :
    gaPseudoscalar3 R * gaPseudoscalar3 R = -1 := by
  have h01 : gaBasis R 0 * gaBasis R 1 = -gaBasis R 1 * gaBasis R 0 :=
    gaBasis_anticomm (by decide : (0 : Fin 3) ≠ 1)
  have h02 : gaBasis R 0 * gaBasis R 2 = -gaBasis R 2 * gaBasis R 0 :=
    gaBasis_anticomm (by decide : (0 : Fin 3) ≠ 2)
  have h12 : gaBasis R 1 * gaBasis R 2 = -gaBasis R 2 * gaBasis R 1 :=
    gaBasis_anticomm (by decide : (1 : Fin 3) ≠ 2)
  have h20 : gaBasis R (2 : Fin 3) * gaBasis R (0 : Fin 3) =
      -gaBasis R (0 : Fin 3) * gaBasis R (2 : Fin 3) :=
    gaBasis_anticomm (by decide : (2 : Fin 3) ≠ 0)
  have h10 : gaBasis R (1 : Fin 3) * gaBasis R (0 : Fin 3) =
      -gaBasis R (0 : Fin 3) * gaBasis R (1 : Fin 3) :=
    gaBasis_anticomm (by decide : (1 : Fin 3) ≠ 0)
  have h21 : gaBasis R (2 : Fin 3) * gaBasis R (1 : Fin 3) =
      -gaBasis R (1 : Fin 3) * gaBasis R (2 : Fin 3) :=
    gaBasis_anticomm (by decide : (2 : Fin 3) ≠ 1)
  calc
    gaPseudoscalar3 R * gaPseudoscalar3 R
        = (gaBasis R 0 * gaBasis R 1) * (gaBasis R 2 * gaBasis R 0) *
            (gaBasis R 1 * gaBasis R 2) := by
          simp only [gaPseudoscalar3, mul_assoc]
    _ = (gaBasis R 0 * gaBasis R 1) * ((-gaBasis R 0) * gaBasis R 2) *
          (gaBasis R 1 * gaBasis R 2) := by rw [h20]
    _ = -((gaBasis R 0 * (gaBasis R 1 * gaBasis R 0)) * gaBasis R 2) *
          (gaBasis R 1 * gaBasis R 2) := by
          simp only [neg_mul, mul_neg, mul_assoc]
    _ = -((gaBasis R 0 * (-gaBasis R 0 * gaBasis R 1)) * gaBasis R 2) *
          (gaBasis R 1 * gaBasis R 2) := by rw [h10]
    _ = ((gaBasis R 0 * gaBasis R 0) * gaBasis R 1 * gaBasis R 2) *
          (gaBasis R 1 * gaBasis R 2) := by
          simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
    _ = gaBasis R 1 * (gaBasis R 2 * gaBasis R 1) * gaBasis R 2 := by
          rw [gaBasis_mul_self, one_mul]
          simp only [mul_assoc]
    _ = gaBasis R 1 * (-gaBasis R 1 * gaBasis R 2) * gaBasis R 2 := by rw [h21]
    _ = -((gaBasis R 1 * gaBasis R 1) * (gaBasis R 2 * gaBasis R 2)) := by
          simp only [neg_mul, mul_neg, mul_assoc]
    _ = -1 := by
          rw [gaBasis_mul_self, gaBasis_mul_self, one_mul]

/-- Bridge between bivectors and the 3D cross product in $E^3$:
$\mathbf{a} \wedge \mathbf{b} = (\mathbf{a} \times \mathbf{b}) I$ (Eq. (6)). -/
theorem gaWedge3_eq_crossProduct_mul_pseudoscalar {R : Type*} [CommRing R] [Invertible (2 : R)]
    (a b : Fin 3 → R) :
    gaWedge a b = gaVec (crossProduct a b) * gaPseudoscalar3 R := by
  have h10' : gaBasis R (1 : Fin 3) * gaBasis R (0 : Fin 3) =
      -gaBasis R (0 : Fin 3) * gaBasis R (1 : Fin 3) :=
    gaBasis_anticomm (by decide : (1 : Fin 3) ≠ 0)
  have h20' : gaBasis R (2 : Fin 3) * gaBasis R (0 : Fin 3) =
      -gaBasis R (0 : Fin 3) * gaBasis R (2 : Fin 3) :=
    gaBasis_anticomm (by decide : (2 : Fin 3) ≠ 0)
  have h21' : gaBasis R (2 : Fin 3) * gaBasis R (1 : Fin 3) =
      -gaBasis R (1 : Fin 3) * gaBasis R (2 : Fin 3) :=
    gaBasis_anticomm (by decide : (2 : Fin 3) ≠ 1)
  have he0I : gaBasis R 0 * gaPseudoscalar3 R = gaBasis R 1 * gaBasis R 2 := by
    simp only [gaPseudoscalar3, ← mul_assoc]
    rw [gaBasis_mul_self, one_mul]
  have he1I : gaBasis R 1 * gaPseudoscalar3 R = -(gaBasis R 0 * gaBasis R 2) := by
    calc
      gaBasis R 1 * (gaBasis R 0 * gaBasis R 1 * gaBasis R 2)
          = (gaBasis R 1 * gaBasis R 0) * gaBasis R 1 * gaBasis R 2 := by
            simp only [mul_assoc]
      _ = (-gaBasis R 0 * gaBasis R 1) * gaBasis R 1 * gaBasis R 2 := by rw [h10']
      _ = -(gaBasis R 0 * (gaBasis R 1 * gaBasis R 1) * gaBasis R 2) := by
            simp only [neg_mul, mul_assoc]
      _ = -(gaBasis R 0 * gaBasis R 2) := by rw [gaBasis_mul_self, mul_one]
  have he2I : gaBasis R 2 * gaPseudoscalar3 R = gaBasis R 0 * gaBasis R 1 := by
    calc
      gaBasis R 2 * (gaBasis R 0 * gaBasis R 1 * gaBasis R 2)
          = (gaBasis R 2 * gaBasis R 0) * gaBasis R 1 * gaBasis R 2 := by
            simp only [mul_assoc]
      _ = (-gaBasis R 0 * gaBasis R 2) * gaBasis R 1 * gaBasis R 2 := by rw [h20']
      _ = -(gaBasis R 0 * (gaBasis R 2 * gaBasis R 1) * gaBasis R 2) := by
            simp only [neg_mul, mul_assoc]
      _ = -(gaBasis R 0 * (-gaBasis R 1 * gaBasis R 2) * gaBasis R 2) := by rw [h21']
      _ = gaBasis R 0 * gaBasis R 1 * (gaBasis R 2 * gaBasis R 2) := by
            simp only [neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = gaBasis R 0 * gaBasis R 1 := by rw [gaBasis_mul_self, mul_one]
  have hwedge :
      gaWedge a b =
        (a 1 * b 2 - a 2 * b 1) • (gaBasis R 1 * gaBasis R 2) +
        (a 0 * b 2 - a 2 * b 0) • (gaBasis R 0 * gaBasis R 2) +
        (a 0 * b 1 - a 1 * b 0) • (gaBasis R 0 * gaBasis R 1) := by
    rw [gaWedge_def, geomProd_eq_sum_basis a b, geomProd_eq_sum_basis b a]
    simp only [Fin.sum_univ_three, gaBasis_mul_self, h10', h20', h21', neg_mul, smul_neg]
    have h2 : ∀ x : euclideanClifford R 3, (⅟ (2 : R)) • ((2 : R) • x) = x := fun x => by
      rw [smul_smul, invOf_mul_self, one_smul]
    conv_rhs => rw [← h2 (_ + _ + _)]
    congr 1
    have hb00 : b 0 * a 0 = a 0 * b 0 := mul_comm _ _
    have hb01 : b 0 * a 1 = a 1 * b 0 := mul_comm _ _
    have hb02 : b 0 * a 2 = a 2 * b 0 := mul_comm _ _
    have hb10 : b 1 * a 0 = a 0 * b 1 := mul_comm _ _
    have hb11 : b 1 * a 1 = a 1 * b 1 := mul_comm _ _
    have hb12 : b 1 * a 2 = a 2 * b 1 := mul_comm _ _
    have hb20 : b 2 * a 0 = a 0 * b 2 := mul_comm _ _
    have hb21 : b 2 * a 1 = a 1 * b 2 := mul_comm _ _
    have hb22 : b 2 * a 2 = a 2 * b 2 := mul_comm _ _
    simp only [two_smul, sub_smul, smul_add, smul_sub,
      hb00, hb01, hb02, hb10, hb11, hb12, hb20, hb21, hb22]
    abel
  rw [hwedge, gaVec_eq_sum_gaBasis (crossProduct a b), Fin.sum_univ_three, add_mul, add_mul]
  simp only [cross_apply, Matrix.cons_val, smul_mul_assoc, he0I, he1I, he2I, smul_neg,
    ← neg_smul, neg_sub]

end EuclideanClifford

section TensorAndProjectiveProducts

/-- The trace of the rank-1 tensor product matrix $\mathbf{a} \otimes \mathbf{b}$ equals the
Euclidean inner product $\mathbf{a} \cdot \mathbf{b}$ (Eq. (15)). -/
theorem trace_vecMulVec_eq_dotProduct {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    Matrix.trace (Matrix.vecMulVec a b) = a ⬝ᵥ b := by
  simp [Matrix.trace, Matrix.vecMulVec, dotProduct]

/-- The geometric product $\mathbf{a}\mathbf{b}$ is the pairing of the tensor product matrix
$\mathbf{a} \otimes \mathbf{b}$ with the basis product matrix $Q_{ij} = \mathbf{e}_i
\mathbf{e}_j$ (Eqs. (7), (9)). -/
theorem geomProd_eq_sum_vecMulVec_basis {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n → R) :
    gaVec a * gaVec b =
      ∑ i : Fin n, ∑ j : Fin n, (Matrix.vecMulVec a b i j) • (gaBasis R i * gaBasis R j) := by
  simpa [Matrix.vecMulVec] using geomProd_eq_sum_basis a b

/-- Projective scaling of the inner product for homogeneous vectors $[\mathbf{a}:w_a]$ and
$[\mathbf{b}:w_b]$ (Eqs. (13), (15)):
$(\mathbf{a}/w_a) \cdot (\mathbf{b}/w_b) = (\mathbf{a}\cdot\mathbf{b}) / (w_a w_b)$. -/
theorem projInner_eq_div {K : Type*} [Field K] {n : ℕ} (a b : Fin n → K) (wa wb : K) :
    ((wa⁻¹ • a) ⬝ᵥ (wb⁻¹ • b)) = (a ⬝ᵥ b) / (wa * wb) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, _root_.mul_inv_rev,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Projective scaling of the outer product for homogeneous vectors $[\mathbf{a}:w_a]$ and
$[\mathbf{b}:w_b]$ (Eqs. (13), (16)):
$\frac{\mathbf{a}}{w_a} \wedge \frac{\mathbf{b}}{w_b} =
\frac{\mathbf{a}\wedge\mathbf{b}}{w_a w_b}$. -/
theorem projWedge_eq_div {K : Type*} [Field K] [Invertible (2 : K)] {n : ℕ}
    (a b : Fin n → K) (wa wb : K) :
    gaWedge (wa⁻¹ • a) (wb⁻¹ • b) = (wa * wb)⁻¹ • gaWedge a b := by
  simp only [gaWedge_def, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm wb⁻¹ wa⁻¹, ← smul_sub, smul_smul]
  congr 1
  rw [_root_.mul_inv_rev]
  ring

/-- Skew-symmetric projective tensor matrix $\tilde{\mathbf{a}} \otimes \tilde{\mathbf{b}} -
(\tilde{\mathbf{a}} \otimes \tilde{\mathbf{b}})^T$ (Eq. (17)). -/
def skewTensorProj {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → R) (wa wb : R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  let ta := Fin.snoc a wa
  let tb := Fin.snoc b wb
  Matrix.vecMulVec ta tb - (Matrix.vecMulVec ta tb)ᵀ

/-- Upper-left $n \times n$ block of `skewTensorProj a b wa wb` equals the skew-symmetric bivector
matrix $\mathbf{a} \otimes \mathbf{b} - \mathbf{b} \otimes \mathbf{a}$ (Eq. (17)). -/
@[simp]
theorem skewTensorProj_castSucc_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → R) (wa wb : R) (i j : Fin n) :
    skewTensorProj a b wa wb i.castSucc j.castSucc = a i * b j - b i * a j := by
  simp [skewTensorProj, Matrix.vecMulVec, Function.swap]
  ring

/-- Last column of `skewTensorProj a b wa wb` at index `i.castSucc` equals the homogeneous
displacement vector component $w_b a_i - w_a b_i$ (Eq. (17)). -/
@[simp]
theorem skewTensorProj_castSucc_last {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → R) (wa wb : R) (i : Fin n) :
    skewTensorProj a b wa wb i.castSucc (Fin.last n) = wb * a i - wa * b i := by
  simp [skewTensorProj, Matrix.vecMulVec, Function.swap]
  ring

/-- Last row of `skewTensorProj a b wa wb` at index `j.castSucc` equals $w_a b_j - w_b a_j$
(Eq. (17)). -/
@[simp]
theorem skewTensorProj_last_castSucc {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → R) (wa wb : R) (j : Fin n) :
    skewTensorProj a b wa wb (Fin.last n) j.castSucc = wa * b j - wb * a j := by
  simp [skewTensorProj, Matrix.vecMulVec, Function.swap]
  ring

end TensorAndProjectiveProducts

end Papers.arxiv_2212_12297
