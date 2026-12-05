module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliana Gabriela Gheorghe, "Fine
   proprieties of Lemoine point and the inscribed conic", arXiv:2201.05631,
   https://arxiv.org/abs/2201.05631. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05631.Basic
public import PaperLib.Geometry.Euclidean.ProjectiveConic

/-!
# Projective-Barycentric Conics and Pole-Chord Midpoint Collinearity (Lemma 2)

Projective-barycentric transition calculus on $\mathbb{R}^2$, affine centers of nonsingular
projective conics, the tangent-polar identity, and the pole-chord midpoint collinearity theorem
(`lemma_polo_tang`) for *Fine proprieties of Lemoine point and the inscribed conic*
(`arXiv:2201.05631`).

## Main declarations
* `baryBasisMatrix`, `baryToProj`, `baryLineToProj`: change-of-coordinates matrix and point/line
  maps between homogeneous barycentric coordinates relative to $\triangle ABC$ and homogeneous
  projective coordinates on $\mathbb{R}^2$.
* `IsConicCenter`, `isConicCenter_unique`, `isConicCenter_map_affineEquiv`,
  `isTangentToConic_polar_of_isOnConic`: affine center of a projective conic (the pole of the line
  at infinity $[0 : 0 : 1]$), uniqueness, affine equivariance, and polar tangency at conic points.
* `lemma_polo_tang`, `ne_midpoint_of_polo_tang`, `mem_line_midpoint_of_polo_tang`,
  `inscribed_conic_center_mem_vertex_tangencyMidpoint`,
  `inscribed_conic_center_mem_three_tangencyMidpoints`: Lemma 2 (`\label{lemma:polo_tang}`)
  showing that the line joining the pole $A$ of a chord $BC$ to the midpoint of $BC$ passes
  through the center $O$ of the conic, together with automatic non-coincidence $A \ne M$ and its
  one- and three-vertex tangency midpoint corollaries (`\label{fig:iscacentro}`).

## Source correspondence
* `main.tex` (`arXiv:2201.05631`), Sections 1--2
  (`\ref{fig:iscacentro}`, `\ref{lemma:polo_tang}`).
-/

public section

open EuclideanGeometry Matrix
open scoped InnerProductSpace Affine Matrix

namespace Papers.arxiv_2201_05631

section BarycentricProjective

/-- The $3 \times 3$ change-of-coordinates matrix whose columns are `affineToProj A`,
`affineToProj B`, and `affineToProj C` for an affinely independent triangle $(A, B, C)$. -/
def baryBasisMatrix {A B C : EuclideanSpace ℝ (Fin 2)}
    (_h : AffineIndependent ℝ ![A, B, C]) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![A 0, B 0, C 0], ![A 1, B 1, C 1], ![1, 1, 1]]

/-- Definitional unfolding of `baryBasisMatrix`. -/
theorem baryBasisMatrix_def {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    baryBasisMatrix h = Matrix.of ![![A 0, B 0, C 0], ![A 1, B 1, C 1], ![1, 1, 1]] := by rfl

/-- The transpose of `baryBasisMatrix h` has rows `affineToProj A`, `affineToProj B`, and
`affineToProj C`. -/
theorem baryBasisMatrix_transpose {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    (baryBasisMatrix h)ᵀ = Matrix.of ![affineToProj A, affineToProj B, affineToProj C] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [baryBasisMatrix_def, affineToProj_def]

/-- The barycentric-to-projective basis matrix of an affinely independent triangle is
nonsingular. -/
theorem baryBasisMatrix_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    (baryBasisMatrix h).det ≠ 0 := by
  rw [← Matrix.det_transpose, baryBasisMatrix_transpose]
  change Matrix.det ![affineToProj A, affineToProj B, affineToProj C] ≠ 0
  rw [ne_eq, affineToProj_det_eq_zero_iff_collinear]
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (Set.mem_insert A {B, C})).mp hcol
  obtain ⟨tB, htB⟩ := hv B (Set.mem_insert_of_mem A (Set.mem_insert B {C}))
  obtain ⟨tC, htC⟩ := hv C (Set.mem_insert_of_mem A (Set.mem_insert_of_mem B rfl))
  have hvB : B -ᵥ A = tB • v := by rw [htB, vadd_vsub]
  have hvC : C -ᵥ A = tC • v := by rw [htC, vadd_vsub]
  have hli := Fintype.linearIndependent_iff.mp
    (affineIndependent_fin_three_iff_linearIndependent_vsub.mp h) ![tC, -tB]
  have hsum : (∑ i : Fin 2, ![tC, -tB] i • ![B -ᵥ A, C -ᵥ A] i) = 0 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hvB, hvC]
    module
  have htB0 : tB = 0 := neg_eq_zero.mp (by simpa using hli hsum 1)
  have hBA : B = A := by rw [htB, htB0, zero_smul, zero_vadd]
  exact h.injective.ne (by decide : (1 : Fin 3) ≠ 0) hBA

/-- Maps homogeneous barycentric coordinates `(u, v, w)` relative to `(A, B, C)` to homogeneous
projective coordinates in `Fin 3 → ℝ`. -/
def baryToProj {A B C : EuclideanSpace ℝ (Fin 2)} (h : AffineIndependent ℝ ![A, B, C])
    (u v w : ℝ) : Fin 3 → ℝ :=
  (baryBasisMatrix h).mulVec ![u, v, w]

/-- Definitional unfolding of `baryToProj`. -/
theorem baryToProj_def {A B C : EuclideanSpace ℝ (Fin 2)} (h : AffineIndependent ℝ ![A, B, C])
    (u v w : ℝ) :
    baryToProj h u v w = (baryBasisMatrix h).mulVec ![u, v, w] := by rfl

/-- Evaluating `baryToProj` at `(1, 0, 0)` gives `affineToProj A`. -/
@[simp] theorem baryToProj_one_zero_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    baryToProj h 1 0 0 = affineToProj A := by
  ext i; fin_cases i <;>
    simp [baryToProj_def, baryBasisMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- Evaluating `baryToProj` at `(0, 1, 0)` gives `affineToProj B`. -/
@[simp] theorem baryToProj_zero_one_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    baryToProj h 0 1 0 = affineToProj B := by
  ext i; fin_cases i <;>
    simp [baryToProj_def, baryBasisMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- Evaluating `baryToProj` at `(0, 0, 1)` gives `affineToProj C`. -/
@[simp] theorem baryToProj_zero_zero_one {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    baryToProj h 0 0 1 = affineToProj C := by
  ext i; fin_cases i <;>
    simp [baryToProj_def, baryBasisMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- Whenever $u + v + w \ne 0$, `baryToProj h u v w` equals
`(u + v + w) • affineToProj (baryPoint A B C u v w)`. -/
theorem baryToProj_eq_smul_affineToProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {u v w : ℝ} (huvw : u + v + w ≠ 0) :
    baryToProj h u v w = (u + v + w) • affineToProj (baryPoint A B C u v w) := by
  have hp : baryPoint A B C u v w =
      ((u + v + w)⁻¹ * u) • A + ((u + v + w)⁻¹ * v) • B + ((u + v + w)⁻¹ * w) • C := by
    simpa only [vsub_eq_sub, sub_zero] using baryPoint_vsub_right A B C 0 huvw
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, baryToProj_def, baryBasisMatrix_def, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, Pi.smul_apply, affineToProj_zero,
      smul_eq_mul, hp, PiLp.add_apply, PiLp.smul_apply]
    field_simp [huvw]
  · simp only [Fin.mk_one, Fin.isValue, baryToProj_def, baryBasisMatrix_def, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, Pi.smul_apply, affineToProj_one,
      smul_eq_mul, hp, PiLp.add_apply, PiLp.smul_apply]
    field_simp [huvw]
  · simp only [Fin.reduceFinMk, Fin.isValue, baryToProj_def, baryBasisMatrix_def, mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, Pi.smul_apply,
      affineToProj_two, smul_eq_mul]
    ring

/-- Maps homogeneous barycentric line coefficients `(u, v, w)` relative to `(A, B, C)` to
homogeneous projective line covector coordinates in `Fin 3 → ℝ`. -/
noncomputable def baryLineToProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (u v w : ℝ) : Fin 3 → ℝ :=
  (baryBasisMatrix h)⁻¹ᵀ.mulVec ![u, v, w]

/-- Definitional unfolding of `baryLineToProj`. -/
theorem baryLineToProj_def {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (u v w : ℝ) :
    baryLineToProj h u v w = (baryBasisMatrix h)⁻¹ᵀ.mulVec ![u, v, w] := by rfl

/-- Projective line-point pairing in barycentric coordinates equals $u x + v y + w z$. -/
theorem dotProduct_baryLineToProj_baryToProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (u v w x y z : ℝ) :
    dotProduct (baryLineToProj h u v w) (baryToProj h x y z) = u * x + v * y + w * z := by
  let T := baryBasisMatrix h
  have hinv : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr (baryBasisMatrix_det_ne_zero h))
  calc dotProduct (T⁻¹ᵀ.mulVec ![u, v, w]) (T.mulVec ![x, y, z])
      = dotProduct (vecMul ![u, v, w] T⁻¹) (T.mulVec ![x, y, z]) := by rw [mulVec_transpose]
    _ = dotProduct ![u, v, w] (T⁻¹.mulVec (T.mulVec ![x, y, z])) := (dotProduct_mulVec _ _ _).symm
    _ = dotProduct ![u, v, w] ((T⁻¹ * T).mulVec ![x, y, z]) := by rw [mulVec_mulVec]
    _ = dotProduct ![u, v, w] ![x, y, z] := by rw [hinv, one_mulVec]
    _ = u * x + v * y + w * z := by simp [dotProduct, Fin.sum_univ_three]

/-- The line at infinity in barycentric coordinates `(1, 1, 1)` maps to `![0, 0, 1]`. -/
@[simp] theorem baryLineToProj_one_one_one {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    baryLineToProj h 1 1 1 = ![0, 0, 1] := by
  let T := baryBasisMatrix h
  have hT : Tᵀ.mulVec ![0, 0, 1] = ![1, 1, 1] := by
    ext i; fin_cases i <;>
      simp [T, baryBasisMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]
  have hinv : T⁻¹ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr (baryBasisMatrix_det_ne_zero h)),
      Matrix.transpose_one]
  rw [baryLineToProj_def, ← hT, mulVec_mulVec]
  change (T⁻¹ᵀ * Tᵀ).mulVec ![0, 0, 1] = ![0, 0, 1]
  rw [hinv, one_mulVec]

end BarycentricProjective

section ConicCenterAndLemma2

/-- An affine point $\Omega \in \mathbb{R}^2$ is the center of the projective conic defined by
$M \in \mathrm{Mat}_{3 \times 3}(\mathbb{R})$ if the polar of $\Omega$ is the line at infinity
$[0 : 0 : 1]$, i.e., $M \cdot \mathrm{affineToProj}(\Omega) = c \cdot (0, 0, 1)$, $c \ne 0$. -/
def IsConicCenter (M : Matrix (Fin 3) (Fin 3) ℝ) (Ω : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ M.mulVec (affineToProj Ω) = c • ![0, 0, 1]

/-- Definitional unfolding of `IsConicCenter`. -/
theorem isConicCenter_def (M : Matrix (Fin 3) (Fin 3) ℝ) (Ω : EuclideanSpace ℝ (Fin 2)) :
    IsConicCenter M Ω = (∃ c : ℝ, c ≠ 0 ∧ M.mulVec (affineToProj Ω) = c • ![0, 0, 1]) := by rfl

/-- Equivalence characterization of `IsConicCenter`. -/
@[simp, grind =] theorem isConicCenter_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    {Ω : EuclideanSpace ℝ (Fin 2)} :
    IsConicCenter M Ω ↔ ∃ c : ℝ, c ≠ 0 ∧ M.mulVec (affineToProj Ω) = c • ![0, 0, 1] := by rfl

/-- A nonsingular projective conic has at most one affine center. -/
theorem isConicCenter_unique {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.det ≠ 0)
    {Ω₁ Ω₂ : EuclideanSpace ℝ (Fin 2)}
    (h₁ : IsConicCenter M Ω₁) (h₂ : IsConicCenter M Ω₂) : Ω₁ = Ω₂ := by
  obtain ⟨c₁, _, hc₁⟩ := h₁
  obtain ⟨c₂, _, hc₂⟩ := h₂
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  have hp₁ : affineToProj Ω₁ = c₁ • M⁻¹.mulVec ![0, 0, 1] := by
    have := congrArg M⁻¹.mulVec hc₁
    rwa [mulVec_mulVec, hinv, one_mulVec, mulVec_smul] at this
  have hp₂ : affineToProj Ω₂ = c₂ • M⁻¹.mulVec ![0, 0, 1] := by
    have := congrArg M⁻¹.mulVec hc₂
    rwa [mulVec_mulVec, hinv, one_mulVec, mulVec_smul] at this
  set v := M⁻¹.mulVec ![0, 0, 1]
  have hv₁ : c₁ * v 2 = 1 := by
    have := congrFun hp₁ 2
    simpa only [affineToProj_two, Pi.smul_apply, smul_eq_mul] using this.symm
  have hv₂ : c₂ * v 2 = 1 := by
    have := congrFun hp₂ 2
    simpa only [affineToProj_two, Pi.smul_apply, smul_eq_mul] using this.symm
  have hceq : c₁ = c₂ := calc
    c₁ = c₁ * (c₂ * v 2) := by rw [hv₂, mul_one]
    _ = c₂ * (c₁ * v 2) := by ring
    _ = c₂ := by rw [hv₁, mul_one]
  exact affineToProj_injective (hp₁.trans (hceq ▸ hp₂.symm))

private lemma affineMatrix_transpose_mulVec_infty {E : Matrix (Fin 3) (Fin 3) ℝ}
    {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hE : ∀ X, E.mulVec (affineToProj X) = affineToProj (e X)) :
    Eᵀ.mulVec ![0, 0, 1] = ![0, 0, 1] := by
  have hrow : ∀ X : EuclideanSpace ℝ (Fin 2),
      E 2 0 * X 0 + E 2 1 * X 1 + E 2 2 = 1 := fun X ↦ by
    have := congrFun (hE X) 2
    simpa [mulVec, dotProduct, Fin.sum_univ_three, affineToProj_def] using this
  have h0 : E 2 2 = 1 := by simpa using hrow 0
  have h1 : E 2 0 = 0 := by
    have := hrow !₂[1, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one,
      mul_zero, add_zero] at this
    linarith
  have h2 : E 2 1 = 0 := by
    have := hrow !₂[0, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
      mul_one, zero_add] at this
    linarith
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three, h0, h1, h2]

/-- Affine equivalences represented in homogeneous coordinates by `E` preserve conic centers. -/
theorem isConicCenter_map_affineEquiv {M E : Matrix (Fin 3) (Fin 3) ℝ} (hEdet : E.det ≠ 0)
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hE : ∀ X, E.mulVec (affineToProj X) = affineToProj (e X))
    (Ω : EuclideanSpace ℝ (Fin 2)) :
    IsConicCenter (E⁻¹ᵀ * M * E⁻¹) (e Ω) ↔ IsConicCenter M Ω := by
  have hEEinv : E * E⁻¹ = 1 := Matrix.mul_nonsing_inv E (isUnit_iff_ne_zero.mpr hEdet)
  have hEinvE : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hEdet)
  have hvec : E⁻¹.mulVec (affineToProj (e Ω)) = affineToProj Ω := by
    rw [← hE Ω, mulVec_mulVec, hEinvE, one_mulVec]
  have hmul : (E⁻¹ᵀ * M * E⁻¹).mulVec (affineToProj (e Ω)) =
      E⁻¹ᵀ.mulVec (M.mulVec (affineToProj Ω)) := by
    rw [← mulVec_mulVec, hvec, mulVec_mulVec]
  have hEt : Eᵀ.mulVec ![0, 0, 1] = ![0, 0, 1] := affineMatrix_transpose_mulVec_infty hE
  have hEinvt : E⁻¹ᵀ.mulVec ![0, 0, 1] = ![0, 0, 1] := by
    have hinvt : E⁻¹ᵀ * Eᵀ = 1 := by
      rw [← Matrix.transpose_mul, hEEinv, Matrix.transpose_one]
    conv_lhs => rw [← hEt]
    rw [mulVec_mulVec, hinvt, one_mulVec]
  constructor
  · rintro ⟨c, hc, hcenter⟩
    refine ⟨c, hc, ?_⟩
    have hinvt : Eᵀ * E⁻¹ᵀ = 1 := by
      rw [← Matrix.transpose_mul, hEinvE, Matrix.transpose_one]
    have := congrArg Eᵀ.mulVec (hmul.symm.trans hcenter)
    rwa [mulVec_mulVec, hinvt, one_mulVec, mulVec_smul, hEt] at this
  · rintro ⟨c, hc, hcenter⟩
    exact ⟨c, hc, hmul.trans (by rw [hcenter, mulVec_smul, hEinvt])⟩

/-- The polar line $M p$ of any homogeneous point $p$ on a symmetric conic $M$ is tangent to $M$. -/
theorem isTangentToConic_polar_of_isOnConic {K : Type*} [CommRing K]
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) {p : Fin 3 → K} (hp : IsOnConic M p) :
    IsTangentToConic M (M.mulVec p) := by
  rw [isTangentToConic_iff, mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec]
  conv_lhs => arg 1; rw [← hMsym.eq, mulVec_transpose]
  rw [← dotProduct_mulVec, mulVec_smul, dotProduct_smul, smul_eq_mul, isOnConic_iff.mp hp, mul_zero]

private def translationProjMatrix (O : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, O 0], ![0, 1, O 1], ![0, 0, 1]]

private lemma translationProjMatrix_det (O : EuclideanSpace ℝ (Fin 2)) :
    (translationProjMatrix O).det = 1 := by
  rw [translationProjMatrix, det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring

private lemma translationProjMatrix_mulVec (O X : EuclideanSpace ℝ (Fin 2)) :
    (translationProjMatrix O).mulVec (affineToProj (X - O)) = affineToProj X := by
  ext i; fin_cases i <;>
    simp [translationProjMatrix, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three]

private lemma polo_tang_centered_equations {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {O A B C : EuclideanSpace ℝ (Fin 2)} (hO : IsConicCenter M O)
    (hB : IsOnConic M (affineToProj B)) (hC : IsOnConic M (affineToProj C))
    (htanB : dotProduct (M.mulVec (affineToProj B)) (affineToProj A) = 0)
    (htanC : dotProduct (M.mulVec (affineToProj C)) (affineToProj A) = 0) :
    ∃ (q00 q01 q11 c : ℝ), c ≠ 0 ∧ q00 * q11 - q01 ^ 2 ≠ 0 ∧
      (let a := A - O; let b := B - O; let d := C - O
       q00 * b 0 ^ 2 + 2 * q01 * b 0 * b 1 + q11 * b 1 ^ 2 + c = 0 ∧
       q00 * d 0 ^ 2 + 2 * q01 * d 0 * d 1 + q11 * d 1 ^ 2 + c = 0 ∧
       (q00 * b 0 + q01 * b 1) * a 0 + (q01 * b 0 + q11 * b 1) * a 1 + c = 0 ∧
       (q00 * d 0 + q01 * d 1) * a 0 + (q01 * d 0 + q11 * d 1) * a 1 + c = 0) := by
  let T := translationProjMatrix O
  let M' := Tᵀ * M * T
  have hM'sym : M'.IsSymm := by
    dsimp [M']
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hMsym.eq]
    simp only [Matrix.mul_assoc]
  have hM'det : M'.det ≠ 0 := by
    simp only [M', T, Matrix.det_mul, Matrix.det_transpose, translationProjMatrix_det, mul_one,
      one_mul]
    exact hMdet
  obtain ⟨c, hc, hOc⟩ := hO
  have hT0 : T.mulVec ![0, 0, 1] = affineToProj O := by
    have h0 : affineToProj (O - O) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    rw [← h0]
    exact translationProjMatrix_mulVec O O
  have hTt : Tᵀ.mulVec ![0, 0, 1] = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [T, translationProjMatrix, mulVec, dotProduct, Fin.sum_univ_three]
  have hM'c : M'.mulVec ![0, 0, 1] = c • ![0, 0, 1] := by
    simp only [M', ← mulVec_mulVec, hT0, hOc, mulVec_smul, hTt]
  have h02 : M' 0 2 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hM'c 0
  have h12 : M' 1 2 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hM'c 1
  have h22 : M' 2 2 = c := by
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hM'c 2
  have h20 : M' 2 0 = 0 := (hM'sym.apply 2 0).symm.trans h02
  have h21 : M' 2 1 = 0 := (hM'sym.apply 2 1).symm.trans h12
  have h10 : M' 1 0 = M' 0 1 := hM'sym.apply 0 1
  set q00 := M' 0 0; set q01 := M' 0 1; set q11 := M' 1 1
  have hqdet : q00 * q11 - q01 ^ 2 ≠ 0 := by
    intro hzero
    apply hM'det
    rw [det_fin_three, h02, h12, h20, h21, h22, h10]
    linear_combination c * hzero
  let a := A - O; let b := B - O; let d := C - O
  have hB' : dotProduct (affineToProj b) (M'.mulVec (affineToProj b)) = 0 := by
    rw [← isOnConic_iff, ← isOnConic_mulVec, translationProjMatrix_mulVec]
    exact hB
  have hC' : dotProduct (affineToProj d) (M'.mulVec (affineToProj d)) = 0 := by
    rw [← isOnConic_iff, ← isOnConic_mulVec, translationProjMatrix_mulVec]
    exact hC
  have htanB' : dotProduct (M'.mulVec (affineToProj b)) (affineToProj a) = 0 := by
    have h1 : dotProduct (M'.mulVec (affineToProj b)) (affineToProj a) =
        dotProduct (M.mulVec (T.mulVec (affineToProj b))) (T.mulVec (affineToProj a)) := by
      dsimp [M']
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [h1, translationProjMatrix_mulVec, translationProjMatrix_mulVec]
    exact htanB
  have htanC' : dotProduct (M'.mulVec (affineToProj d)) (affineToProj a) = 0 := by
    have h1 : dotProduct (M'.mulVec (affineToProj d)) (affineToProj a) =
        dotProduct (M.mulVec (T.mulVec (affineToProj d))) (T.mulVec (affineToProj a)) := by
      dsimp [M']
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [h1, translationProjMatrix_mulVec, translationProjMatrix_mulVec]
    exact htanC
  simp only [mulVec, dotProduct, Fin.sum_univ_three, affineToProj_zero, affineToProj_one,
    affineToProj_two, h02, h12, h20, h21, h22, h10] at hB' hC' htanB' htanC'
  refine ⟨q00, q01, q11, c, hc, hqdet, ?_, ?_, ?_, ?_⟩
  · linear_combination hB'
  · linear_combination hC'
  · linear_combination htanB'
  · linear_combination htanC'

/-- **Lemma 2 (`\label{lemma:polo_tang}`, `main.tex:220-230`)**: Let $BC$ ($B \ne C$) be a chord of
a nonsingular conic centered at $O$, and let $M$ be the midpoint of $BC$. If the tangents to the
conic at $B$ and $C$ meet at $A$, then $A$, $M$, and $O$ are collinear. -/
theorem lemma_polo_tang {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {O A B C : EuclideanSpace ℝ (Fin 2)} (hBC : B ≠ C) (hO : IsConicCenter M O)
    (hB : IsOnConic M (affineToProj B)) (hC : IsOnConic M (affineToProj C))
    (htanB : dotProduct (M.mulVec (affineToProj B)) (affineToProj A) = 0)
    (htanC : dotProduct (M.mulVec (affineToProj C)) (affineToProj A) = 0) :
    Collinear ℝ ({A, midpoint ℝ B C, O} : Set (EuclideanSpace ℝ (Fin 2))) := by
  obtain ⟨q00, q01, q11, c, _, hqdet, hB', hC', htanB', htanC'⟩ :=
    polo_tang_centered_equations hMsym hMdet hO hB hC htanB htanC
  dsimp only at hB' hC' htanB' htanC'
  let a := A - O; let b := B - O; let d := C - O
  set u0 := q00 * (b 0 - d 0) + q01 * (b 1 - d 1)
  set u1 := q01 * (b 0 - d 0) + q11 * (b 1 - d 1)
  have hlinA : u0 * a 0 + u1 * a 1 = 0 := by linear_combination htanB' - htanC'
  have hlinM : u0 * (b 0 + d 0) + u1 * (b 1 + d 1) = 0 := by linear_combination hB' - hC'
  set Δ := a 0 * (b 1 + d 1) - a 1 * (b 0 + d 0)
  have hΔ : Δ = 0 := by
    by_contra hΔne
    have hu0 : u0 = 0 := (mul_eq_zero.mp (by
      linear_combination (b 1 + d 1) * hlinA - a 1 * hlinM : u0 * Δ = 0)).resolve_right hΔne
    have hu1 : u1 = 0 := (mul_eq_zero.mp (by
      linear_combination a 0 * hlinM - (b 0 + d 0) * hlinA : u1 * Δ = 0)).resolve_right hΔne
    have hbd0 : b 0 - d 0 = 0 := (mul_eq_zero.mp (by
      linear_combination q11 * hu0 - q01 * hu1 :
        (q00 * q11 - q01 ^ 2) * (b 0 - d 0) = 0)).resolve_left hqdet
    have hbd1 : b 1 - d 1 = 0 := (mul_eq_zero.mp (by
      linear_combination -q01 * hu0 + q00 * hu1 :
        (q00 * q11 - q01 ^ 2) * (b 1 - d 1) = 0)).resolve_left hqdet
    apply hBC
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      have : B 0 - O 0 - (C 0 - O 0) = 0 := hbd0
      linarith
    · simp only [Fin.mk_one, Fin.isValue]
      have : B 1 - O 1 - (C 1 - O 1) = 0 := hbd1
      linarith
  have hdet0 : Matrix.det ![affineToProj O, affineToProj A, affineToProj (midpoint ℝ B C)] = 0 := by
    rw [det_affineToProj]
    have hm0 : midpoint ℝ B C 0 - O 0 = (b 0 + d 0) / 2 := by
      simp [midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, b, d]; ring
    have hm1 : midpoint ℝ B C 1 - O 1 = (b 1 + d 1) / 2 := by
      simp [midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, b, d]; ring
    rw [hm0, hm1]
    change a 0 * ((b 1 + d 1) / 2) - a 1 * ((b 0 + d 0) / 2) = 0
    linear_combination (1 / 2 : ℝ) * hΔ
  have hcol : Collinear ℝ ({O, A, midpoint ℝ B C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (affineToProj_det_eq_zero_iff_collinear O A (midpoint ℝ B C)).mp hdet0
  have hset : ({A, midpoint ℝ B C, O} : Set (EuclideanSpace ℝ (Fin 2))) =
      {O, A, midpoint ℝ B C} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rwa [hset]

/-- The pole $A$ of a nondegenerate chord $BC$ ($B \ne C$) of a nonsingular central conic cannot
coincide with the midpoint of $BC$. -/
theorem ne_midpoint_of_polo_tang {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (hMdet : M.det ≠ 0) {O A B C : EuclideanSpace ℝ (Fin 2)} (hBC : B ≠ C)
    (hO : IsConicCenter M O) (hB : IsOnConic M (affineToProj B))
    (hC : IsOnConic M (affineToProj C))
    (htanB : dotProduct (M.mulVec (affineToProj B)) (affineToProj A) = 0)
    (htanC : dotProduct (M.mulVec (affineToProj C)) (affineToProj A) = 0) :
    A ≠ midpoint ℝ B C := by
  intro hAM
  obtain ⟨q00, q01, q11, c, hc, hqdet, hB', hC', htanB', htanC'⟩ :=
    polo_tang_centered_equations hMsym hMdet hO hB hC htanB htanC
  dsimp only at hB' hC' htanB' htanC'
  let a := A - O; let b := B - O; let d := C - O
  have ha0 : 2 * a 0 = b 0 + d 0 := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hAM
    simp only [midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, invOf_eq_inv] at h0
    dsimp [a, b, d]
    linarith
  have ha1 : 2 * a 1 = b 1 + d 1 := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hAM
    simp only [midpoint, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, invOf_eq_inv] at h1
    dsimp [a, b, d]
    linarith
  have hBC_of_sub : b 0 - d 0 = 0 → b 1 - d 1 = 0 → B = C := fun h0 h1 ↦ by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      have : B 0 - O 0 - (C 0 - O 0) = 0 := by simpa [b, d] using h0
      linarith
    · simp only [Fin.mk_one, Fin.isValue]
      have : B 1 - O 1 - (C 1 - O 1) = 0 := by simpa [b, d] using h1
      linarith
  set u0 := q00 * (b 0 - d 0) + q01 * (b 1 - d 1)
  set u1 := q01 * (b 0 - d 0) + q11 * (b 1 - d 1)
  have hub : u0 * b 0 + u1 * b 1 = 0 := by
    linear_combination 2 * hB' - 2 * htanB' +
      (q00 * b 0 + q01 * b 1) * ha0 + (q01 * b 0 + q11 * b 1) * ha1
  have hud : u0 * d 0 + u1 * d 1 = 0 := by
    linear_combination 2 * htanC' - 2 * hC' -
      (q00 * d 0 + q01 * d 1) * ha0 - (q01 * d 0 + q11 * d 1) * ha1
  have hdet_bd : b 0 * d 1 - b 1 * d 0 = 0 := by
    by_contra hne
    have hu0 : u0 = 0 := (mul_eq_zero.mp (by
      linear_combination d 1 * hub - b 1 * hud : u0 * (b 0 * d 1 - b 1 * d 0) = 0)).resolve_right
        hne
    have hu1 : u1 = 0 := (mul_eq_zero.mp (by
      linear_combination -d 0 * hub + b 0 * hud : u1 * (b 0 * d 1 - b 1 * d 0) = 0)).resolve_right
        hne
    have hbd0 : b 0 - d 0 = 0 := (mul_eq_zero.mp (by
      linear_combination q11 * hu0 - q01 * hu1 :
        (q00 * q11 - q01 ^ 2) * (b 0 - d 0) = 0)).resolve_left hqdet
    have hbd1 : b 1 - d 1 = 0 := (mul_eq_zero.mp (by
      linear_combination -q01 * hu0 + q00 * hu1 :
        (q00 * q11 - q01 ^ 2) * (b 1 - d 1) = 0)).resolve_left hqdet
    exact hBC (hBC_of_sub hbd0 hbd1)
  set w0 := q00 * (b 0 + d 0) + q01 * (b 1 + d 1)
  set w1 := q01 * (b 0 + d 0) + q11 * (b 1 + d 1)
  have hwv : w0 * (b 0 - d 0) + w1 * (b 1 - d 1) = 0 := by linear_combination hB' - hC'
  have hws : w0 * (b 0 + d 0) + w1 * (b 1 + d 1) = -4 * c := by
    linear_combination 2 * htanB' + 2 * htanC' - w0 * ha0 - w1 * ha1
  have hc4 : (4 * c) ≠ 0 := mul_ne_zero (by norm_num) hc
  have hbd0 : b 0 - d 0 = 0 := (mul_eq_zero.mp (by
    linear_combination (b 0 - d 0) * hws - (b 0 + d 0) * hwv - 2 * w1 * hdet_bd :
      (4 * c) * (b 0 - d 0) = 0)).resolve_left hc4
  have hbd1 : b 1 - d 1 = 0 := (mul_eq_zero.mp (by
    linear_combination (b 1 - d 1) * hws - (b 1 + d 1) * hwv + 2 * w0 * hdet_bd :
      (4 * c) * (b 1 - d 1) = 0)).resolve_left hc4
  exact hBC (hBC_of_sub hbd0 hbd1)

/-- Corollary of `lemma_polo_tang`: the center $O$ lies on `line[ℝ, A, midpoint ℝ B C]`. -/
theorem mem_line_midpoint_of_polo_tang {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {O A B C : EuclideanSpace ℝ (Fin 2)}
    (hBC : B ≠ C) (hO : IsConicCenter M O)
    (hB : IsOnConic M (affineToProj B)) (hC : IsOnConic M (affineToProj C))
    (htanB : dotProduct (M.mulVec (affineToProj B)) (affineToProj A) = 0)
    (htanC : dotProduct (M.mulVec (affineToProj C)) (affineToProj A) = 0) :
    O ∈ line[ℝ, A, midpoint ℝ B C] := by
  have hAM := ne_midpoint_of_polo_tang hMsym hMdet hBC hO hB hC htanB htanC
  have hcol := lemma_polo_tang hMsym hMdet hBC hO hB hC htanB htanC
  exact hcol.mem_affineSpan_of_mem_of_ne (Set.mem_insert A _)
    (Set.mem_insert_of_mem A (Set.mem_insert _ _))
    (Set.mem_insert_of_mem A (Set.mem_insert_of_mem _ (Set.mem_singleton O))) hAM

/-- Figure `\ref{fig:iscacentro}` (right, `main.tex:151`): if a nonsingular conic centered at $O$
touches sides $AC$ and $AB$ at $B'$ and $C'$ ($B' \ne C'$), then $O$ lies on the line joining
vertex $A$ to the midpoint of $B'C'$. -/
theorem inscribed_conic_center_mem_vertex_tangencyMidpoint {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {O A B' C' : EuclideanSpace ℝ (Fin 2)}
    (hB'C' : B' ≠ C') (hO : IsConicCenter M O)
    (hB' : IsOnConic M (affineToProj B')) (hC' : IsOnConic M (affineToProj C'))
    (htanB' : dotProduct (M.mulVec (affineToProj B')) (affineToProj A) = 0)
    (htanC' : dotProduct (M.mulVec (affineToProj C')) (affineToProj A) = 0) :
    O ∈ line[ℝ, A, midpoint ℝ B' C'] :=
  mem_line_midpoint_of_polo_tang hMsym hMdet hB'C' hO hB' hC' htanB' htanC'

/-- Figure `\ref{fig:iscacentro}` (right, `main.tex:151`): if $A', B', C'$ are pairwise distinct
tangency points of a nonsingular conic centered at $O$ with tangents at $B', C'$ meeting at $A$,
at $C', A'$ meeting at $B$, and at $A', B'$ meeting at $C$, then $O$ lies on all three lines
joining $A, B, C$ to the midpoints of $\triangle A'B'C'$. -/
theorem inscribed_conic_center_mem_three_tangencyMidpoints {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0) {O A B C A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hB'C' : B' ≠ C') (hC'A' : C' ≠ A') (hA'B' : A' ≠ B') (hO : IsConicCenter M O)
    (hA' : IsOnConic M (affineToProj A')) (hB' : IsOnConic M (affineToProj B'))
    (hC' : IsOnConic M (affineToProj C'))
    (htanB'_A : dotProduct (M.mulVec (affineToProj B')) (affineToProj A) = 0)
    (htanC'_A : dotProduct (M.mulVec (affineToProj C')) (affineToProj A) = 0)
    (htanC'_B : dotProduct (M.mulVec (affineToProj C')) (affineToProj B) = 0)
    (htanA'_B : dotProduct (M.mulVec (affineToProj A')) (affineToProj B) = 0)
    (htanA'_C : dotProduct (M.mulVec (affineToProj A')) (affineToProj C) = 0)
    (htanB'_C : dotProduct (M.mulVec (affineToProj B')) (affineToProj C) = 0) :
    O ∈ line[ℝ, A, midpoint ℝ B' C'] ∧
      O ∈ line[ℝ, B, midpoint ℝ C' A'] ∧
      O ∈ line[ℝ, C, midpoint ℝ A' B'] :=
  ⟨inscribed_conic_center_mem_vertex_tangencyMidpoint hMsym hMdet hB'C' hO hB' hC'
      htanB'_A htanC'_A,
   inscribed_conic_center_mem_vertex_tangencyMidpoint hMsym hMdet hC'A' hO hC' hA'
      htanC'_B htanA'_B,
   inscribed_conic_center_mem_vertex_tangencyMidpoint hMsym hMdet hA'B' hO hA' hB'
      htanA'_C htanB'_C⟩

end ConicCenterAndLemma2

end Papers.arxiv_2201_05631
