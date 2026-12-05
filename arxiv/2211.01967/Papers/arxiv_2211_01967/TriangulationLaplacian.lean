module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viviana Giunzioni, John E. Ortiz G., Adrien
   Merlini, Simon B. Adrian, Francesco P. Andriulli, "On a Calder\'on preconditioner for the
   symmetric formulation of the electroencephalography forward problem without barycentric
   refinements", arXiv:2211.01967 (v1), https://arxiv.org/abs/2211.01967, DOI:
   https://doi.org/10.1016/j.jcp.2023.112374. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytic Primal Cotangent Laplacian, Surface Gradients, and Positive Semidefiniteness

This module formalizes the primal cotangent Laplace–Beltrami discretization from Section 2.4
(`\label{sec:further_notation}`, Eqs. (447), (452)) and Appendix B
(`\label{sec:appendix_dualLap}`, Eq. `\label{eqn:Delta_anal}`, lines 1285–1316) of Giunzioni,
Ortiz G., Merlini, Adrian, and Andriulli, *On a Calderón preconditioner for the symmetric
formulation of the electroencephalography forward problem without barycentric refinements*
(`arXiv:2211.01967v1`):

1. **Euclidean triangle angle, Heron area, and cotangent stiffness identities**: law-of-cosines
   interior angle `triangleAngle`, cosine sum identity, `cotangent_offDiag_formula`, row-sum
   cancellation (`elementStiffness_rowSum_zero`), `elementStiffness_quadratic_eq`, and
   nonnegativity of the local $3 \times 3$ stiffness quadratic form.
2. **Valid `TriangularCell` and primal matrix `PosSemidef`**: `TriangularCell` carries strict
   triangle-inequality validity (`isTriangleSides_edge`) and Heron area consistency
   (`area_sq_eq`), yielding global symmetry, all-ones nullspace, and `Matrix.PosSemidef` for
   `localElementMatrix` and `assemblePrimalLaplacian`.
3. **3D Euclidean triangle geometry and surface gradients (Eq. (447))**: `Triangle3D` with
   non-collinear vertex coordinates in `EuclideanSpace ℝ (Fin 3)`, explicit nodal P1 surface
   gradients `surfGrad`, exact equivalence with `localElementMatrix`, and Eq. (447) assembly
   formulas. Barycentric refinement, dual assembly (Eqs. (448), (1328)), and concrete regular
   tetrahedron witnesses live in `Papers.arxiv_2211_01967.BarycentricDualLaplacian`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_01967

open Matrix
open scoped InnerProductSpace

/-! ### 1. Triangle Interior Angles, Heron Area, and Local Cotangent Stiffness -/

/-- Interior angle of a triangle opposite side `c`, given adjacent sides `a` and `b`, defined by
the law of cosines $\arccos\big(\frac{a^2 + b^2 - c^2}{2ab}\big)$. -/
def triangleAngle (a b c : ℝ) : ℝ :=
  Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b))

theorem triangleAngle_def (a b c : ℝ) :
    triangleAngle a b c = Real.arccos ((a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b)) := by rfl

/-- Swapping the two adjacent sides leaves `triangleAngle` unchanged. -/
theorem triangleAngle_comm (a b c : ℝ) : triangleAngle a b c = triangleAngle b a c := by
  simp only [triangleAngle_def]
  rw [add_comm (a ^ 2) (b ^ 2), mul_comm (2 * a) b, ← mul_assoc, mul_comm 2 b, mul_assoc]

/-- Predicate stating that `(a, b, c)` are strictly positive side lengths satisfying the strict
triangle inequalities. -/
def IsTriangleSides (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ a < b + c ∧ b < c + a

theorem isTriangleSides_def (a b c : ℝ) :
    IsTriangleSides a b c ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧ a < b + c ∧ b < c + a := by rfl

/-- Permuting `(a, b, c) ↦ (b, c, a)` preserves `IsTriangleSides`. -/
theorem IsTriangleSides.rotate {a b c : ℝ} (h : IsTriangleSides a b c) :
    IsTriangleSides b c a := by
  rcases h with ⟨ha, hb, hc, hab, hbc, hca⟩
  exact ⟨hb, hc, ha, hbc, hca, hab⟩

/-- Swapping the two adjacent sides `a` and `b` preserves `IsTriangleSides`. -/
theorem IsTriangleSides.swap_left {a b c : ℝ} (h : IsTriangleSides a b c) :
    IsTriangleSides b a c := by
  rcases h with ⟨ha, hb, hc, hab, hbc, hca⟩
  refine ⟨hb, ha, hc, by linarith, by linarith, by linarith⟩

/-- Reversing `(a, b, c) ↦ (c, b, a)` preserves `IsTriangleSides`. -/
theorem IsTriangleSides.reverse {a b c : ℝ} (h : IsTriangleSides a b c) :
    IsTriangleSides c b a :=
  h.swap_left.rotate.rotate

/-- Heron's squared area expression
$\frac{(a + b + c)(-a + b + c)(a - b + c)(a + b - c)}{16}$. -/
def heronAreaSq (a b c : ℝ) : ℝ :=
  (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) / 16

theorem heronAreaSq_def (a b c : ℝ) :
    heronAreaSq a b c =
      (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) / 16 := by rfl

/-- Heron's squared area is strictly positive for valid triangle side lengths. -/
theorem heronAreaSq_pos {a b c : ℝ} (h : IsTriangleSides a b c) :
    0 < heronAreaSq a b c := by
  rcases h with ⟨ha, hb, hc, hab, hbc, hca⟩
  rw [heronAreaSq_def]
  have h1 : 0 < a + b + c := by linarith
  have h2 : 0 < -a + b + c := by linarith
  have h3 : 0 < a - b + c := by linarith
  have h4 : 0 < a + b - c := by linarith
  positivity

/-- Positive triples with positive Heron squared area satisfy the strict triangle inequalities. -/
theorem isTriangleSides_of_heronAreaSq_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hH : 0 < heronAreaSq a b c) : IsTriangleSides a b c := by
  rw [heronAreaSq_def] at hH
  have hsum : 0 < a + b + c := by linarith
  have hprod : 0 < (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) := by linarith
  have h1 : 0 < -a + b + c := by
    by_contra hle; push Not at hle
    have h2 : 0 < a - b + c := by by_contra hle2; push Not at hle2; linarith
    have h3 : 0 < a + b - c := by by_contra hle3; push Not at hle3; linarith
    nlinarith [mul_pos hsum h2, mul_nonpos_of_nonpos_of_nonneg hle h3.le]
  have h2 : 0 < a - b + c := by
    by_contra hle; push Not at hle
    have h3 : 0 < a + b - c := by by_contra hle3; push Not at hle3; linarith
    nlinarith [mul_pos hsum h1, mul_nonpos_of_nonpos_of_nonneg hle h3.le]
  have h3 : 0 < a + b - c := by
    by_contra hle; push Not at hle; nlinarith [mul_pos (mul_pos hsum h1) h2]
  exact ⟨ha, hb, hc, by linarith, by linarith, by linarith⟩

/-- For valid triangle sides `(a, b, c)`, the law-of-cosines ratio lies strictly in `(-1, 1)`. -/
theorem lawOfCosines_mem_Ioo {a b c : ℝ} (h : IsTriangleSides a b c) :
    (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) ∈ Set.Ioo (-1 : ℝ) 1 := by
  rcases h with ⟨ha, hb, hc, hab, hbc, hca⟩
  have hden : 0 < 2 * a * b := by positivity
  rw [Set.mem_Ioo, lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor <;> nlinarith

/-- Cosine of `triangleAngle a b c` recovers `(a^2 + b^2 - c^2) / (2 a b)`. -/
theorem cos_triangleAngle {a b c : ℝ} (h : IsTriangleSides a b c) :
    Real.cos (triangleAngle a b c) = (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a * b) := by
  have hmem := lawOfCosines_mem_Ioo h
  rw [triangleAngle_def]
  exact Real.cos_arccos hmem.1.le hmem.2.le

/-- Sine of `triangleAngle a b c` is strictly positive for valid triangle side lengths. -/
theorem sin_triangleAngle_pos {a b c : ℝ} (h : IsTriangleSides a b c) :
    0 < Real.sin (triangleAngle a b c) := by
  have hmem := lawOfCosines_mem_Ioo h
  rw [triangleAngle_def, Real.sin_arccos]
  exact Real.sqrt_pos.mpr (by nlinarith [hmem.1, hmem.2])

/-- Cosine of the sum of two interior angles equals minus the cosine of the third angle:
$\cos(\theta_{c,m} + \theta_{c,n}) = -\frac{a^2 + b^2 - d^2}{2ab}$. -/
theorem cos_triangleAngle_add_eq_neg_cos {a b d : ℝ} (h : IsTriangleSides a b d) :
    Real.cos (triangleAngle d b a + triangleAngle d a b) =
      -((a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b)) := by
  have hcosA := cos_triangleAngle h.rotate.swap_left
  have hcosB := cos_triangleAngle h.rotate.rotate
  have hsinA := sin_triangleAngle_pos h.rotate.swap_left
  have hsinB := sin_triangleAngle_pos h.rotate.rotate
  rcases h with ⟨ha, hb, hd, hab, hbd, hda⟩
  set p := (d ^ 2 + b ^ 2 - a ^ 2) / (2 * d * b)
  set q := (d ^ 2 + a ^ 2 - b ^ 2) / (2 * d * a)
  set r := (a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b)
  have hsin_sq_A : Real.sin (triangleAngle d b a) ^ 2 = 1 - p ^ 2 := by
    have := Real.sin_sq_add_cos_sq (triangleAngle d b a); rw [hcosA] at this; linarith
  have hsin_sq_B : Real.sin (triangleAngle d a b) ^ 2 = 1 - q ^ 2 := by
    have := Real.sin_sq_add_cos_sq (triangleAngle d a b); rw [hcosB] at this; linarith
  have hsq_rhs : (p * q + r) ^ 2 = (1 - p ^ 2) * (1 - q ^ 2) := by
    simp only [p, q, r]; field_simp [ha.ne', hb.ne', hd.ne']; ring
  have hsin_prod_sq :
      (Real.sin (triangleAngle d b a) * Real.sin (triangleAngle d a b)) ^ 2 =
        (p * q + r) ^ 2 := by
    rw [mul_pow, hsin_sq_A, hsin_sq_B, hsq_rhs]
  have hpqr_pos : 0 < p * q + r := by
    have hnum :
        (d ^ 2 + b ^ 2 - a ^ 2) * (d ^ 2 + a ^ 2 - b ^ 2) +
          2 * d ^ 2 * (a ^ 2 + b ^ 2 - d ^ 2) =
          (d ^ 2 - (a - b) ^ 2) * ((a + b) ^ 2 - d ^ 2) := by ring
    have hident : p * q + r =
        ((d ^ 2 + b ^ 2 - a ^ 2) * (d ^ 2 + a ^ 2 - b ^ 2) +
          2 * d ^ 2 * (a ^ 2 + b ^ 2 - d ^ 2)) / (4 * a * b * d ^ 2) := by
      simp only [p, q, r]; field_simp [ha.ne', hb.ne', hd.ne']; ring
    rw [hident, hnum]
    exact div_pos (mul_pos (by nlinarith) (by nlinarith)) (by positivity)
  have hsin_prod_eq :
      Real.sin (triangleAngle d b a) * Real.sin (triangleAngle d a b) = p * q + r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsin_prod_sq with h1 | h2
    · exact h1
    · linarith [mul_pos hsinA hsinB]
  rw [Real.cos_add, hcosA, hcosB, hsin_prod_eq]; ring

/-- Off-diagonal cotangent stiffness identity (Eq. `\label{eqn:Delta_anal}`): on a triangle of
area `area ≠ 0` with edge lengths `a, b, d`,
$\frac{a b}{4\,\mathrm{area}}\cos(\theta_{c,m} + \theta_{c,n}) =
-\frac{a^2 + b^2 - d^2}{8\,\mathrm{area}}$. -/
theorem cotangent_offDiag_formula {a b d area : ℝ} (h : IsTriangleSides a b d)
    (harea : area ≠ 0) :
    (a * b / (4 * area)) * Real.cos (triangleAngle d b a + triangleAngle d a b) =
      -(a ^ 2 + b ^ 2 - d ^ 2) / (8 * area) := by
  rcases h with ⟨ha, hb, hd, hab, hbd, hda⟩
  rw [cos_triangleAngle_add_eq_neg_cos ⟨ha, hb, hd, hab, hbd, hda⟩]
  field_simp [ha.ne', hb.ne', harea]; ring

/-- Row-sum cancellation for a single triangular element's cotangent stiffness entries. -/
theorem elementStiffness_rowSum_zero (a b d area : ℝ) :
    a ^ 2 / (4 * area) + -(a ^ 2 + b ^ 2 - d ^ 2) / (8 * area) +
      -(a ^ 2 + d ^ 2 - b ^ 2) / (8 * area) = 0 := by ring

/-- Local $3 \times 3$ triangle stiffness quadratic form identity. -/
theorem elementStiffness_quadratic_eq (a b d area u₀ u₁ u₂ : ℝ) :
    (a ^ 2 / (4 * area)) * u₀ ^ 2 + (b ^ 2 / (4 * area)) * u₁ ^ 2 +
      (d ^ 2 / (4 * area)) * u₂ ^ 2 +
      2 * (-(a ^ 2 + b ^ 2 - d ^ 2) / (8 * area)) * u₀ * u₁ +
      2 * (-(a ^ 2 + d ^ 2 - b ^ 2) / (8 * area)) * u₀ * u₂ +
      2 * (-(b ^ 2 + d ^ 2 - a ^ 2) / (8 * area)) * u₁ * u₂ =
      ((a ^ 2 + b ^ 2 - d ^ 2) * (u₀ - u₁) ^ 2 +
        (a ^ 2 + d ^ 2 - b ^ 2) * (u₀ - u₂) ^ 2 +
        (b ^ 2 + d ^ 2 - a ^ 2) * (u₁ - u₂) ^ 2) / (8 * area) := by ring

/-- Nonnegativity of the local $3 \times 3$ element stiffness quadratic form for every valid
Euclidean triangle of area `area > 0`. -/
theorem elementStiffness_quadratic_nonneg {a b d area : ℝ} (h : IsTriangleSides a b d)
    (harea : 0 < area) (u₀ u₁ u₂ : ℝ) :
    0 ≤ (a ^ 2 / (4 * area)) * u₀ ^ 2 + (b ^ 2 / (4 * area)) * u₁ ^ 2 +
      (d ^ 2 / (4 * area)) * u₂ ^ 2 +
      2 * (-(a ^ 2 + b ^ 2 - d ^ 2) / (8 * area)) * u₀ * u₁ +
      2 * (-(a ^ 2 + d ^ 2 - b ^ 2) / (8 * area)) * u₀ * u₂ +
      2 * (-(b ^ 2 + d ^ 2 - a ^ 2) / (8 * area)) * u₁ * u₂ := by
  have hmem := lawOfCosines_mem_Ioo h
  rcases h with ⟨ha, hb, hd, _⟩
  have hden : 0 < 2 * a * b := by positivity
  have hlt1 := (div_lt_iff₀ hden).mp hmem.2
  have hgt1 := (lt_div_iff₀ hden).mp hmem.1
  have hdisc : (a ^ 2 + b ^ 2 - d ^ 2) ^ 2 ≤ 4 * a ^ 2 * b ^ 2 := by nlinarith
  have hrew :
      (a ^ 2 / (4 * area)) * u₀ ^ 2 + (b ^ 2 / (4 * area)) * u₁ ^ 2 +
        (d ^ 2 / (4 * area)) * u₂ ^ 2 +
        2 * (-(a ^ 2 + b ^ 2 - d ^ 2) / (8 * area)) * u₀ * u₁ +
        2 * (-(a ^ 2 + d ^ 2 - b ^ 2) / (8 * area)) * u₀ * u₂ +
        2 * (-(b ^ 2 + d ^ 2 - a ^ 2) / (8 * area)) * u₁ * u₂ =
        (2 * a ^ 2 * (u₀ - u₂) ^ 2 - 2 * (a ^ 2 + b ^ 2 - d ^ 2) * (u₀ - u₂) * (u₁ - u₂) +
          2 * b ^ 2 * (u₁ - u₂) ^ 2) / (8 * area) := by ring
  rw [hrew]
  refine div_nonneg ?_ (by positivity)
  have hident :
      2 * a ^ 2 * (2 * a ^ 2 * (u₀ - u₂) ^ 2 -
        2 * (a ^ 2 + b ^ 2 - d ^ 2) * (u₀ - u₂) * (u₁ - u₂) + 2 * b ^ 2 * (u₁ - u₂) ^ 2) =
      (2 * a ^ 2 * (u₀ - u₂) - (a ^ 2 + b ^ 2 - d ^ 2) * (u₁ - u₂)) ^ 2 +
        (4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - d ^ 2) ^ 2) * (u₁ - u₂) ^ 2 := by ring
  have hnonneg_mul :
      0 ≤ 2 * a ^ 2 * (2 * a ^ 2 * (u₀ - u₂) ^ 2 -
        2 * (a ^ 2 + b ^ 2 - d ^ 2) * (u₀ - u₂) * (u₁ - u₂) + 2 * b ^ 2 * (u₁ - u₂) ^ 2) := by
    rw [hident]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hnonneg_mul (by positivity)

/-! ### 2. `TriangularCell`, Local Stiffness `PosSemidef`, and Primal Assembly -/

/-- Triangular cell `c` in a surface mesh with `nV` vertices, equipped with vertex indices
`vert`, opposite edge lengths `edge`, positive area `area`, strict triangle-inequality validity,
and Heron's squared-area consistency. -/
structure TriangularCell (nV : ℕ) where
  /-- Global vertex indices of the three corners of the triangle. -/
  vert : Fin 3 → Fin nV
  /-- Opposite edge lengths `edge a` (length of the side opposite corner `a`). -/
  edge : Fin 3 → ℝ
  /-- Area $|c| > 0$ of the triangular cell. -/
  area : ℝ
  /-- Strict positivity of the cell area. -/
  area_pos : 0 < area
  /-- Strict positivity and strict triangle inequalities for `(edge 0, edge 1, edge 2)`. -/
  isTriangleSides_edge : IsTriangleSides (edge 0) (edge 1) (edge 2)
  /-- Consistency of `area^2` with Heron's squared-area formula. -/
  area_sq_eq : area ^ 2 = heronAreaSq (edge 0) (edge 1) (edge 2)

/-- Extensionality for `TriangularCell`. -/
@[ext]
theorem TriangularCell.ext {nV : ℕ} {c₁ c₂ : TriangularCell nV}
    (hvert : c₁.vert = c₂.vert) (hedge : c₁.edge = c₂.edge) (harea : c₁.area = c₂.area) :
    c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TriangularCell.mk.injEq]; exact ⟨hvert, hedge, harea⟩

/-- The area of a `TriangularCell` equals the square root of Heron's squared-area expression. -/
theorem area_eq_sqrt_heronAreaSq {nV : ℕ} (c : TriangularCell nV) :
    c.area = Real.sqrt (heronAreaSq (c.edge 0) (c.edge 1) (c.edge 2)) := by
  rw [← c.area_sq_eq, Real.sqrt_sq c.area_pos.le]

private def thirdCorner : Fin 3 → Fin 3 → Fin 3
  | 0, 1 => 2 | 1, 0 => 2 | 0, 2 => 1 | 2, 0 => 1 | 1, 2 => 0 | 2, 1 => 0 | _, _ => 0

/-- Local $3 \times 3$ cotangent stiffness matrix of a triangular cell `c`
(Eq. `\label{eqn:Delta_anal}`). -/
def localElementMatrix {nV : ℕ} (c : TriangularCell nV) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    if a = b then c.edge a ^ 2 / (4 * c.area)
    else -(c.edge a ^ 2 + c.edge b ^ 2 - c.edge (thirdCorner a b) ^ 2) / (8 * c.area)

/-- Diagonal entry formula for `localElementMatrix`. -/
@[simp]
theorem localElementMatrix_apply_diag {nV : ℕ} (c : TriangularCell nV) (a : Fin 3) :
    localElementMatrix c a a = c.edge a ^ 2 / (4 * c.area) := by
  simp [localElementMatrix]

/-- Off-diagonal entry formula for `localElementMatrix` in terms of the third corner `d`. -/
theorem localElementMatrix_apply_ne {nV : ℕ} (c : TriangularCell nV) {a b d : Fin 3}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    localElementMatrix c a b =
      -(c.edge a ^ 2 + c.edge b ^ 2 - c.edge d ^ 2) / (8 * c.area) := by
  fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all [localElementMatrix, thirdCorner]

/-- Symmetry of the local $3 \times 3$ element stiffness matrix. -/
theorem isSymm_localElementMatrix {nV : ℕ} (c : TriangularCell nV) :
    (localElementMatrix c).IsSymm := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [localElementMatrix, thirdCorner] <;> ring

/-- Every row sum of the local $3 \times 3$ element stiffness matrix vanishes. -/
theorem sum_localElementMatrix_row {nV : ℕ} (c : TriangularCell nV) (a : Fin 3) :
    ∑ b : Fin 3, localElementMatrix c a b = 0 := by
  fin_cases a <;> simp [Fin.sum_univ_three, localElementMatrix, thirdCorner] <;> ring

/-- Quadratic form evaluation of `localElementMatrix c`. -/
theorem dotProduct_localElementMatrix_mulVec {nV : ℕ} (c : TriangularCell nV) (u : Fin 3 → ℝ) :
    u ⬝ᵥ (localElementMatrix c *ᵥ u) =
      (c.edge 0 ^ 2 / (4 * c.area)) * u 0 ^ 2 +
        (c.edge 1 ^ 2 / (4 * c.area)) * u 1 ^ 2 +
        (c.edge 2 ^ 2 / (4 * c.area)) * u 2 ^ 2 +
        2 * (-(c.edge 0 ^ 2 + c.edge 1 ^ 2 - c.edge 2 ^ 2) / (8 * c.area)) * u 0 * u 1 +
        2 * (-(c.edge 0 ^ 2 + c.edge 2 ^ 2 - c.edge 1 ^ 2) / (8 * c.area)) * u 0 * u 2 +
        2 * (-(c.edge 1 ^ 2 + c.edge 2 ^ 2 - c.edge 0 ^ 2) / (8 * c.area)) * u 1 * u 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, localElementMatrix, thirdCorner,
    Matrix.of_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

/-- Nonnegativity of `u ⬝ᵥ (localElementMatrix c *ᵥ u)` for every valid cell. -/
theorem dotProduct_localElementMatrix_mulVec_nonneg {nV : ℕ} (c : TriangularCell nV)
    (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ (localElementMatrix c *ᵥ u) := by
  rw [dotProduct_localElementMatrix_mulVec]
  exact elementStiffness_quadratic_nonneg c.isTriangleSides_edge c.area_pos (u 0) (u 1) (u 2)

/-- Positive semidefiniteness of the local $3 \times 3$ element stiffness matrix. -/
theorem posSemidef_localElementMatrix {nV : ℕ} (c : TriangularCell nV) :
    (localElementMatrix c).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_localElementMatrix c)) fun u ↦ by
      rw [star_trivial]; exact dotProduct_localElementMatrix_mulVec_nonneg c u

/-- Global primal cotangent Laplace–Beltrami stiffness matrix $\mathbf{\Delta}$ assembled over a
finite family of triangular cells `cells : Fin nC → TriangularCell nV`
(Eq. `\label{eqn:Delta_anal}`). -/
def assemblePrimalLaplacian {nV nC : ℕ} (cells : Fin nC → TriangularCell nV) :
    Matrix (Fin nV) (Fin nV) ℝ :=
  Matrix.of fun m n ↦
    ∑ c : Fin nC, ∑ a : Fin 3, ∑ b : Fin 3,
      if (cells c).vert a = m ∧ (cells c).vert b = n then localElementMatrix (cells c) a b else 0

/-- Entrywise expansion of `assemblePrimalLaplacian`. -/
theorem assemblePrimalLaplacian_apply {nV nC : ℕ} (cells : Fin nC → TriangularCell nV)
    (m n : Fin nV) :
    assemblePrimalLaplacian cells m n =
      ∑ c : Fin nC, ∑ a : Fin 3, ∑ b : Fin 3,
        if (cells c).vert a = m ∧ (cells c).vert b = n then
          localElementMatrix (cells c) a b
        else 0 := by rfl

/-- The assembled primal Laplace–Beltrami stiffness matrix is symmetric. -/
theorem isSymm_assemblePrimalLaplacian {nV nC : ℕ} (cells : Fin nC → TriangularCell nV) :
    (assemblePrimalLaplacian cells).IsSymm := by
  ext m n
  simp only [Matrix.transpose_apply, assemblePrimalLaplacian_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hsym := Matrix.IsSymm.apply (isSymm_localElementMatrix (cells c)) a b
  split_ifs with h₁ h₂ h₂
  · exact hsym.symm
  · exact absurd ⟨h₁.2, h₁.1⟩ h₂
  · exact absurd ⟨h₂.2, h₂.1⟩ h₁
  · rfl

/-- Element-by-element bilinear form decomposition of `assemblePrimalLaplacian`. -/
theorem dotProduct_assemblePrimalLaplacian_mulVec {nV nC : ℕ}
    (cells : Fin nC → TriangularCell nV) (u v : Fin nV → ℝ) :
    u ⬝ᵥ (assemblePrimalLaplacian cells *ᵥ v) =
      ∑ c : Fin nC, (fun a ↦ u ((cells c).vert a)) ⬝ᵥ
        (localElementMatrix (cells c) *ᵥ (fun b ↦ v ((cells c).vert b))) := by
  have hswap : ∀ (f : Fin nV → Fin nV → Fin nC → Fin 3 → Fin 3 → ℝ),
      (∑ m, ∑ n, ∑ c, ∑ a, ∑ b, f m n c a b) = ∑ c, ∑ a, ∑ b, ∑ m, ∑ n, f m n c a b := by
    intro f
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin nV)))
      (t := (Finset.univ : Finset (Fin nC)))]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin nV)))
      (t := (Finset.univ : Finset (Fin 3)))]
  simp only [dotProduct, Matrix.mulVec, assemblePrimalLaplacian_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single ((cells c).vert a)
    (fun m _ hm ↦ Finset.sum_eq_zero fun n _ ↦ by simp [Ne.symm hm])
    (fun h ↦ absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single ((cells c).vert b) (fun n _ hn ↦ by simp [Ne.symm hn])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp

/-- The assembled primal Laplace–Beltrami stiffness matrix is positive semidefinite. -/
theorem posSemidef_assemblePrimalLaplacian {nV nC : ℕ}
    (cells : Fin nC → TriangularCell nV) :
    (assemblePrimalLaplacian cells).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_assemblePrimalLaplacian cells)) fun u ↦ ?_
  rw [star_trivial, dotProduct_assemblePrimalLaplacian_mulVec]
  exact Finset.sum_nonneg fun c _ ↦ dotProduct_localElementMatrix_mulVec_nonneg (cells c) _

/-- **Nullspace of the primal discrete Laplace–Beltrami matrix (Section 2.4 line 452)**:
$\mathbf{\Delta} \mathbf{1}_{N_V} = \mathbf{0}$. -/
theorem mulVec_assemblePrimalLaplacian_ones {nV nC : ℕ} (cells : Fin nC → TriangularCell nV) :
    (assemblePrimalLaplacian cells).mulVec (fun _ ↦ 1) = 0 := by
  ext m
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, assemblePrimalLaplacian_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : (cells c).vert a = m
  · simp only [ha, true_and]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin 3,
        (∑ n : Fin nV, if (cells c).vert b = n then localElementMatrix (cells c) a b else 0) =
          localElementMatrix (cells c) a b := fun b ↦ by simp
    simp_rw [hinner]
    exact sum_localElementMatrix_row (cells c) a
  · refine Finset.sum_eq_zero fun n _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    simp [ha]

/-! ### 3. 3D Euclidean Triangle Geometry and Surface Gradients (Eq. (447)) -/

/-- Nondegenerate 3D Euclidean triangle with global vertex indices `vert` and vertex positions
`pos : Fin 3 → EuclideanSpace ℝ (Fin 3)`, certified non-collinear by positivity of the edge Gram
determinant. -/
structure Triangle3D (nV : ℕ) where
  /-- Global vertex indices of the three corners of the triangle. -/
  vert : Fin 3 → Fin nV
  /-- 3D Euclidean coordinates of the three triangle vertices. -/
  pos : Fin 3 → EuclideanSpace ℝ (Fin 3)
  /-- Non-collinearity expressed via strict positivity of the 2-edge Gram determinant. -/
  noncollinear :
    0 < ‖pos 1 - pos 0‖ ^ 2 * ‖pos 2 - pos 0‖ ^ 2 - ⟪pos 1 - pos 0, pos 2 - pos 0⟫_ℝ ^ 2

private def nextCorner : Fin 3 → Fin 3
  | 0 => 1 | 1 => 2 | 2 => 0

/-- Edge vector opposite corner `a` of a 3D triangle, oriented cyclically so that
`oppEdge 0 + oppEdge 1 + oppEdge 2 = 0`. -/
def Triangle3D.oppEdge {nV : ℕ} (T : Triangle3D nV) : Fin 3 → EuclideanSpace ℝ (Fin 3)
  | 0 => T.pos 2 - T.pos 1
  | 1 => T.pos 0 - T.pos 2
  | 2 => T.pos 1 - T.pos 0

@[simp] theorem Triangle3D.oppEdge_zero {nV : ℕ} (T : Triangle3D nV) :
    T.oppEdge 0 = T.pos 2 - T.pos 1 := by simp [Triangle3D.oppEdge]

@[simp] theorem Triangle3D.oppEdge_one {nV : ℕ} (T : Triangle3D nV) :
    T.oppEdge 1 = T.pos 0 - T.pos 2 := by simp [Triangle3D.oppEdge]

@[simp] theorem Triangle3D.oppEdge_two {nV : ℕ} (T : Triangle3D nV) :
    T.oppEdge 2 = T.pos 1 - T.pos 0 := by simp [Triangle3D.oppEdge]

theorem Triangle3D.oppEdge_sum_zero {nV : ℕ} (T : Triangle3D nV) :
    T.oppEdge 0 + T.oppEdge 1 + T.oppEdge 2 = 0 := by simp

private def Triangle3D.gramDet {nV : ℕ} (T : Triangle3D nV) : ℝ :=
  ‖T.pos 1 - T.pos 0‖ ^ 2 * ‖T.pos 2 - T.pos 0‖ ^ 2 - ⟪T.pos 1 - T.pos 0, T.pos 2 - T.pos 0⟫_ℝ ^ 2

private theorem norm_sub_sq_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_comm y x]
  ring

private theorem Triangle3D.gramDet_eq_cyclic {nV : ℕ} (T : Triangle3D nV) (a : Fin 3) :
    T.gramDet = ‖T.oppEdge a‖ ^ 2 * ‖T.oppEdge (nextCorner a)‖ ^ 2 -
      ⟪T.oppEdge (nextCorner a), T.oppEdge a⟫_ℝ ^ 2 := by
  set u := T.pos 1 - T.pos 0
  set v := T.pos 2 - T.pos 0
  have he0 : T.pos 2 - T.pos 1 = v - u := by simp only [u, v]; abel
  have h02 : T.pos 0 - T.pos 2 = -v := by simp only [v]; abel
  fin_cases a <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Triangle3D.gramDet,
      Triangle3D.oppEdge_zero, Triangle3D.oppEdge_one, Triangle3D.oppEdge_two, nextCorner]
  · rw [he0, h02, norm_neg, norm_sub_sq_inner v u, inner_neg_left,
      inner_sub_right v v u, real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring
  · rw [h02, norm_neg, inner_neg_right]; ring
  · rw [he0, norm_sub_sq_inner v u, inner_sub_left v u u,
      real_inner_self_eq_norm_sq, real_inner_comm u v]
    ring

/-- Constant surface gradient $\nabla_{\Gamma}\lambda_a$ of the P1 nodal pyramid basis function
at corner `a` of `T`, orthogonal to `T.oppEdge a` and lying in the plane of `T`. -/
def Triangle3D.surfGrad {nV : ℕ} (T : Triangle3D nV) (a : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  T.gramDet⁻¹ •
    (‖T.oppEdge a‖ ^ 2 • T.oppEdge (nextCorner a) -
      ⟪T.oppEdge (nextCorner a), T.oppEdge a⟫_ℝ • T.oppEdge a)

/-- Surface gradient $\nabla_\Gamma \lambda_a$ is orthogonal to the opposite edge `oppEdge a`. -/
theorem Triangle3D.inner_surfGrad_oppEdge {nV : ℕ} (T : Triangle3D nV) (a : Fin 3) :
    ⟪T.surfGrad a, T.oppEdge a⟫_ℝ = 0 := by
  rw [Triangle3D.surfGrad]
  simp only [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

/-- Surface gradient duality: `⟪T.surfGrad a, T.pos a - T.pos b⟫_ℝ = 1` for every `b ≠ a`. -/
theorem Triangle3D.inner_surfGrad_sub_pos {nV : ℕ} (T : Triangle3D nV) {a b : Fin 3}
    (hba : b ≠ a) : ⟪T.surfGrad a, T.pos a - T.pos b⟫_ℝ = 1 := by
  have hcyc : ∀ x : Fin 3, ⟪T.surfGrad x, T.oppEdge (nextCorner x)⟫_ℝ = 1 := fun x ↦ by
    rw [Triangle3D.surfGrad]
    simp only [real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm (T.oppEdge (nextCorner x)) (T.oppEdge x)]
    rw [← sq, ← T.gramDet_eq_cyclic x]
    exact inv_mul_cancel₀ T.noncollinear.ne'
  have h01 : T.pos 0 - T.pos 1 = T.oppEdge 1 + T.oppEdge 0 := by simp
  have h02 : T.pos 0 - T.pos 2 = T.oppEdge 1 := by simp
  have h10 : T.pos 1 - T.pos 0 = T.oppEdge 2 := by simp
  have h12 : T.pos 1 - T.pos 2 = T.oppEdge 2 + T.oppEdge 1 := by simp
  have h20 : T.pos 2 - T.pos 0 = T.oppEdge 0 + T.oppEdge 2 := by simp
  have h21 : T.pos 2 - T.pos 1 = T.oppEdge 0 := by simp
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hba ⊢
  · exact absurd rfl hba
  · rw [h01, inner_add_right, T.inner_surfGrad_oppEdge, add_zero]; exact hcyc 0
  · rw [h02]; exact hcyc 0
  · rw [h10]; exact hcyc 1
  · exact absurd rfl hba
  · rw [h12, inner_add_right, T.inner_surfGrad_oppEdge, add_zero]; exact hcyc 1
  · rw [h20, inner_add_right, T.inner_surfGrad_oppEdge, add_zero]; exact hcyc 2
  · rw [h21]; exact hcyc 2
  · exact absurd rfl hba

/-- The three P1 nodal surface gradients on a 3D triangle sum to zero. -/
theorem Triangle3D.sum_surfGrad {nV : ℕ} (T : Triangle3D nV) :
    ∑ a : Fin 3, T.surfGrad a = 0 := by
  have hopp0 : T.oppEdge 0 = -(T.oppEdge 1 + T.oppEdge 2) := by
    have h := T.oppEdge_sum_zero; rw [add_assoc] at h; exact eq_neg_of_add_eq_zero_left h
  have hn12 : ‖T.oppEdge 0‖ ^ 2 =
      ‖T.oppEdge 1‖ ^ 2 + 2 * ⟪T.oppEdge 1, T.oppEdge 2⟫_ℝ + ‖T.oppEdge 2‖ ^ 2 := by
    rw [hopp0, norm_neg, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm (T.oppEdge 2) (T.oppEdge 1)]
    ring
  have hsum_num :
      (‖T.oppEdge 0‖ ^ 2 • T.oppEdge 1 - ⟪T.oppEdge 1, T.oppEdge 0⟫_ℝ • T.oppEdge 0) +
      (‖T.oppEdge 1‖ ^ 2 • T.oppEdge 2 - ⟪T.oppEdge 2, T.oppEdge 1⟫_ℝ • T.oppEdge 1) +
      (‖T.oppEdge 2‖ ^ 2 • T.oppEdge 0 - ⟪T.oppEdge 0, T.oppEdge 2⟫_ℝ • T.oppEdge 2) = 0 := by
    rw [hn12, hopp0, inner_neg_right, inner_add_right, real_inner_self_eq_norm_sq,
      inner_neg_left, inner_add_left, real_inner_self_eq_norm_sq,
      real_inner_comm (T.oppEdge 2) (T.oppEdge 1)]
    module
  rw [Fin.sum_univ_three]
  simp only [Triangle3D.surfGrad, nextCorner, ← smul_add]
  rw [hsum_num, smul_zero]

/-- Each surface gradient lies in the 2D tangent plane spanned by the triangle edges. -/
theorem Triangle3D.surfGrad_mem_span {nV : ℕ} (T : Triangle3D nV) (a : Fin 3) :
    T.surfGrad a ∈ Submodule.span ℝ ({T.pos 1 - T.pos 0, T.pos 2 - T.pos 0} : Set _) := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    Submodule.span ℝ {T.pos 1 - T.pos 0, T.pos 2 - T.pos 0}
  have he1 : T.pos 1 - T.pos 0 ∈ S := Submodule.subset_span (by simp)
  have he2 : T.pos 2 - T.pos 0 ∈ S := Submodule.subset_span (by simp)
  have hopp : ∀ x : Fin 3, T.oppEdge x ∈ S := fun x ↦ by
    fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show T.oppEdge 0 = (T.pos 2 - T.pos 0) - (T.pos 1 - T.pos 0) by simp]
      exact S.sub_mem he2 he1
    · rw [show T.oppEdge 1 = -(T.pos 2 - T.pos 0) by simp]; exact S.neg_mem he2
    · simpa using he1
  exact S.smul_mem _ (S.sub_mem (S.smul_mem _ (hopp (nextCorner a))) (S.smul_mem _ (hopp a)))

private theorem heronAreaSq_toTriangularCell_aux {nV : ℕ} (T : Triangle3D nV) :
    heronAreaSq ‖T.oppEdge 0‖ ‖T.oppEdge 1‖ ‖T.oppEdge 2‖ = T.gramDet / 4 := by
  have he0 : ‖T.oppEdge 0‖ ^ 2 =
      ‖T.pos 2 - T.pos 0‖ ^ 2 - 2 * ⟪T.pos 1 - T.pos 0, T.pos 2 - T.pos 0⟫_ℝ +
        ‖T.pos 1 - T.pos 0‖ ^ 2 := by
    rw [show T.oppEdge 0 = (T.pos 2 - T.pos 0) - (T.pos 1 - T.pos 0) by simp,
      norm_sub_sq_inner, real_inner_comm (T.pos 2 - T.pos 0)]
  have he1 : ‖T.oppEdge 1‖ ^ 2 = ‖T.pos 2 - T.pos 0‖ ^ 2 := by
    rw [show T.oppEdge 1 = -(T.pos 2 - T.pos 0) by simp, norm_neg]
  have hexp : ∀ x y z : ℝ, heronAreaSq x y z =
      (2 * x ^ 2 * y ^ 2 + 2 * y ^ 2 * z ^ 2 + 2 * z ^ 2 * x ^ 2 -
        x ^ 4 - y ^ 4 - z ^ 4) / 16 := fun x y z ↦ by rw [heronAreaSq_def]; ring
  rw [hexp, show ‖T.oppEdge 0‖ ^ 4 = (‖T.oppEdge 0‖ ^ 2) ^ 2 by ring,
    show ‖T.oppEdge 1‖ ^ 4 = (‖T.oppEdge 1‖ ^ 2) ^ 2 by ring,
    show ‖T.oppEdge 2‖ ^ 4 = (‖T.oppEdge 2‖ ^ 2) ^ 2 by ring,
    he0, he1, Triangle3D.oppEdge_two]
  dsimp [Triangle3D.gramDet]; ring

/-- Induced `TriangularCell` of a 3D nondegenerate triangle `T`, with side lengths `‖T.oppEdge a‖`
and area `Real.sqrt T.gramDet / 2`. -/
def Triangle3D.toTriangularCell {nV : ℕ} (T : Triangle3D nV) : TriangularCell nV where
  vert := T.vert
  edge := fun a ↦ ‖T.oppEdge a‖
  area := Real.sqrt T.gramDet / 2
  area_pos := div_pos (Real.sqrt_pos.mpr T.noncollinear) (by norm_num)
  area_sq_eq := by
    have hnn : 0 ≤ T.gramDet := T.noncollinear.le
    rw [div_pow, Real.sq_sqrt hnn, heronAreaSq_toTriangularCell_aux]; ring
  isTriangleSides_edge := by
    have hdet := T.noncollinear
    have hn1 : 0 < ‖T.oppEdge 2‖ := by
      by_contra hle; push Not at hle
      have hv : T.pos 1 - T.pos 0 = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [hv, norm_zero, inner_zero_left] at hdet; norm_num at hdet
    have hn2 : 0 < ‖T.oppEdge 1‖ := by
      by_contra hle; push Not at hle
      rw [Triangle3D.oppEdge_one, show T.pos 0 - T.pos 2 = -(T.pos 2 - T.pos 0) by abel,
        norm_neg] at hle
      have hv : T.pos 2 - T.pos 0 = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      rw [hv, norm_zero, inner_zero_right] at hdet; norm_num at hdet
    have hn0 : 0 < ‖T.oppEdge 0‖ := by
      by_contra hle; push Not at hle
      have hz : T.pos 2 - T.pos 1 = 0 := norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      have heq : T.pos 2 - T.pos 0 = T.pos 1 - T.pos 0 := by rw [sub_eq_zero.mp hz]
      rw [heq, real_inner_self_eq_norm_sq] at hdet
      linarith [sq_nonneg (‖T.pos 1 - T.pos 0‖ ^ 2)]
    exact isTriangleSides_of_heronAreaSq_pos hn0 hn2 hn1
      (by rw [heronAreaSq_toTriangularCell_aux]; exact div_pos T.noncollinear (by norm_num))

@[simp] theorem Triangle3D.toTriangularCell_vert {nV : ℕ} (T : Triangle3D nV) :
    T.toTriangularCell.vert = T.vert := by rw [Triangle3D.toTriangularCell]

@[simp] theorem Triangle3D.toTriangularCell_edge {nV : ℕ} (T : Triangle3D nV) :
    T.toTriangularCell.edge = fun a ↦ ‖T.oppEdge a‖ := by rw [Triangle3D.toTriangularCell]

@[simp] theorem Triangle3D.toTriangularCell_area {nV : ℕ} (T : Triangle3D nV) :
    T.toTriangularCell.area = Real.sqrt
      (‖T.pos 1 - T.pos 0‖ ^ 2 * ‖T.pos 2 - T.pos 0‖ ^ 2 -
        ⟪T.pos 1 - T.pos 0, T.pos 2 - T.pos 0⟫_ℝ ^ 2) / 2 := by
  rw [Triangle3D.toTriangularCell]; rfl

private theorem Triangle3D.inner_surfGrad_self {nV : ℕ} (T : Triangle3D nV) (a : Fin 3) :
    ⟪T.surfGrad a, T.surfGrad a⟫_ℝ = ‖T.oppEdge a‖ ^ 2 / T.gramDet := by
  have hgram : T.gramDet ≠ 0 := T.noncollinear.ne'
  have hcyc := T.gramDet_eq_cyclic a
  rw [Triangle3D.surfGrad, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_inner, norm_smul, norm_smul, mul_pow, mul_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
    real_inner_smul_right]
  set u := ‖T.oppEdge a‖ ^ 2; set v := ‖T.oppEdge (nextCorner a)‖ ^ 2
  set w := ⟪T.oppEdge (nextCorner a), T.oppEdge a⟫_ℝ
  rw [show T.gramDet⁻¹ * (T.gramDet⁻¹ * (u ^ 2 * v - 2 * (u * (w * w)) + w ^ 2 * u)) =
        T.gramDet⁻¹ * (T.gramDet⁻¹ * (u * (u * v - w ^ 2))) by ring, ← hcyc]
  field_simp [hgram]

/-- Exact equivalence between the $L^2$-integrated surface gradient inner product on a 3D triangle
and the cotangent `localElementMatrix`. -/
theorem area_mul_inner_surfGrad_eq_localElementMatrix {nV : ℕ} (T : Triangle3D nV)
    (a b : Fin 3) :
    T.toTriangularCell.area * ⟪T.surfGrad a, T.surfGrad b⟫_ℝ =
      localElementMatrix T.toTriangularCell a b := by
  have harea_pos : 0 < T.toTriangularCell.area := T.toTriangularCell.area_pos
  have hgram_eq : T.gramDet = 4 * T.toTriangularCell.area ^ 2 := by
    have hnn : 0 ≤ T.gramDet := T.noncollinear.le
    rw [Triangle3D.toTriangularCell_area]
    change T.gramDet = 4 * (Real.sqrt T.gramDet / 2) ^ 2
    rw [div_pow, Real.sq_sqrt hnn]; ring
  by_cases hab : a = b
  · subst hab
    rw [localElementMatrix_apply_diag, T.inner_surfGrad_self, hgram_eq,
      Triangle3D.toTriangularCell_edge]
    field_simp [harea_pos.ne']
  · obtain ⟨d, had, hbd⟩ : ∃ d : Fin 3, a ≠ d ∧ b ≠ d := by
      fin_cases a <;> fin_cases b <;> try exact absurd rfl hab
      all_goals first
        | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩
        | exact ⟨2, by decide, by decide⟩
    have hsum : T.surfGrad d = -(T.surfGrad a + T.surfGrad b) := by
      have h0 := T.sum_surfGrad
      have hdecomp : ∑ x : Fin 3, T.surfGrad x = T.surfGrad a + T.surfGrad b + T.surfGrad d := by
        rw [Fin.sum_univ_three]
        fin_cases a <;> fin_cases b <;> fin_cases d <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
          first | contradiction | abel
      rw [hdecomp] at h0; exact eq_neg_of_add_eq_zero_right h0
    have hdd : ⟪T.surfGrad d, T.surfGrad d⟫_ℝ =
        ⟪T.surfGrad a, T.surfGrad a⟫_ℝ + 2 * ⟪T.surfGrad a, T.surfGrad b⟫_ℝ +
          ⟪T.surfGrad b, T.surfGrad b⟫_ℝ := by
      rw [hsum, inner_neg_left, inner_neg_right, neg_neg, inner_add_left, inner_add_right,
        inner_add_right, real_inner_comm (T.surfGrad b) (T.surfGrad a)]
      ring
    have hin : ⟪T.surfGrad a, T.surfGrad b⟫_ℝ =
        -(‖T.oppEdge a‖ ^ 2 + ‖T.oppEdge b‖ ^ 2 - ‖T.oppEdge d‖ ^ 2) / (2 * T.gramDet) := by
      rw [show ⟪T.surfGrad a, T.surfGrad b⟫_ℝ =
            (⟪T.surfGrad d, T.surfGrad d⟫_ℝ - ⟪T.surfGrad a, T.surfGrad a⟫_ℝ -
              ⟪T.surfGrad b, T.surfGrad b⟫_ℝ) / 2 by linarith [hdd],
        T.inner_surfGrad_self, T.inner_surfGrad_self, T.inner_surfGrad_self]
      ring
    rw [localElementMatrix_apply_ne _ hab had hbd, hin, hgram_eq,
      Triangle3D.toTriangularCell_edge]
    field_simp [harea_pos.ne']; ring

/-- **Primal surface-gradient stiffness formula (Section 2.4 Eq. (447))**: bilinear form
identity $u^{\mathsf{T}}\mathbf{\Delta}v =
\sum_c |c| \langle \nabla_{\Gamma} u_h, \nabla_{\Gamma} v_h \rangle$. -/
theorem dotProduct_assemblePrimalLaplacian_eq_sum_surfGrad {nV nC : ℕ}
    (T : Fin nC → Triangle3D nV) (u v : Fin nV → ℝ) :
    u ⬝ᵥ (assemblePrimalLaplacian (fun c ↦ (T c).toTriangularCell) *ᵥ v) =
      ∑ c : Fin nC, (T c).toTriangularCell.area *
        ⟪∑ a : Fin 3, u ((T c).vert a) • (T c).surfGrad a,
          ∑ b : Fin 3, v ((T c).vert b) • (T c).surfGrad b⟫_ℝ := by
  rw [dotProduct_assemblePrimalLaplacian_mulVec]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Triangle3D.toTriangularCell_vert]
  rw [sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [inner_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right,
    ← area_mul_inner_surfGrad_eq_localElementMatrix (T c) a b]
  ring

/-- **Entrywise primal surface-gradient formula (Section 2.4 Eq. (447))**:
$\mathbf{\Delta}_{mn} = (\nabla_\Gamma \lambda_m, \nabla_\Gamma \lambda_n)_{L^2(\Gamma_h)}$. -/
theorem assemblePrimalLaplacian_apply_eq_sum_surfGrad {nV nC : ℕ}
    (T : Fin nC → Triangle3D nV) (m n : Fin nV) :
    assemblePrimalLaplacian (fun c ↦ (T c).toTriangularCell) m n =
      ∑ c : Fin nC, (T c).toTriangularCell.area *
        ⟪∑ a : Fin 3, (if (T c).vert a = m then (1 : ℝ) else 0) • (T c).surfGrad a,
          ∑ b : Fin 3, (if (T c).vert b = n then (1 : ℝ) else 0) • (T c).surfGrad b⟫_ℝ := by
  have h := dotProduct_assemblePrimalLaplacian_eq_sum_surfGrad T (Pi.single m 1) (Pi.single n 1)
  have hsingle : Pi.single m (1 : ℝ) ⬝ᵥ (assemblePrimalLaplacian
      (fun c ↦ (T c).toTriangularCell) *ᵥ Pi.single n 1) =
      assemblePrimalLaplacian (fun c ↦ (T c).toTriangularCell) m n := by
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsingle] at h
  simpa only [Pi.single_apply, eq_comm] using h

end Papers.arxiv_2211_01967
end
