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
public import Papers.arxiv_2201_05631.Conics
public import Papers.arxiv_2201_05631.InscribedConics
public import Papers.arxiv_2201_05631.LemoineGeometry
public import Papers.arxiv_2201_05631.OrthicConic

/-!
# Main Theorems: Central Reflection Affine Reduction, Perspector Theorem, and Steiner Uniqueness

Complete formalization of the central-reflection affine reduction lemma, Theorem 3 (perspector
characterization of the center of an inscribed conic), the Steiner inellipse uniqueness corollary,
and non-degenerate planar witnesses for *Fine proprieties of Lemoine point and the inscribed
conic* (`arXiv:2201.05631`).

## Main declarations
* `centralReflect`, `centralReflectionHexA₁`, `centralReflectionHexA₂`,
  `centralReflectionHexB₁`, `centralReflectionHexB₂`, `centralReflectionHexC₁`,
  `centralReflectionHexC₂`, `centralReflectionCircumconicBaryMatrix`,
  `centralReflectionCircumconicProjMatrix`, `exists_affineEquiv_inscribedEllipse_to_orthicConic`:
  Lemma 5 (`\label{fig:ferramenta_hexagono}` and Section 3.3), constructing the centrally reflected
  triangle $\triangle A'B'C'$ across the center $\Omega$ of an inscribed ellipse $\gamma$, the
  six-point hexagon with opposite parallel and congruent sides, its circumscribed ellipse $\Gamma$
  centered at $\Omega$, and an affine equivalence mapping $\Gamma$ to the unit circle, $\Omega$ to
  the Lemoine point, the perspector $P$ to the orthocenter, and $\gamma$ to the orthic conic.
* `thm_perspector_ellipse`, `thm_perspector`: Theorem 3 (`\label{thm:perspector}`), proving both
  via the central-reflection affine reduction to `thm_anticomplement` (for inscribed ellipses) and
  in full projective generality (for all central inscribed conics) that the center of an inscribed
  conic is the complement of the isotomic conjugate of its perspector.
* `corollary_steiner_unique_fixed_perspector`: Corollary (`main.tex:399-403`), proving that the
  Steiner inellipse centered at the centroid $G$ is the unique central inscribed conic whose
  perspector coincides with its center.
* `nonvacuity_witness_acute_triangle`: Concrete acute planar triangle witness instantiating
  `thm_ortic`, `thm_anticomplement`, `thm_perspector_ellipse`, and
  `corollary_steiner_unique_fixed_perspector`.

## Source correspondence
* `main.tex` (`arXiv:2201.05631`), Sections 1 and 3:
  - Lemma 5 (`\label{fig:ferramenta_hexagono}`, lines 373--386):
    `exists_affineEquiv_inscribedEllipse_to_orthicConic`.
  - Theorem 3 (`\label{thm:perspector}`, lines 175--178, 393--397): `thm_perspector_ellipse`,
    `thm_perspector`.
  - Corollary (lines 399--403): `corollary_steiner_unique_fixed_perspector`.
-/

public section

open EuclideanGeometry Matrix
open scoped InnerProductSpace Affine Matrix

namespace Papers.arxiv_2201_05631

section CentralReflectionAndPerspector

/-- Central reflection $X' = 2 \Omega - X$ of a point $X$ across $\Omega$. -/
noncomputable def centralReflect {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (Ω X : P) : P :=
  (-1 : ℝ) • (X -ᵥ Ω) +ᵥ Ω

/-- Definitional unfolding of `centralReflect`. -/
theorem centralReflect_def {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (Ω X : P) : centralReflect Ω X = (-1 : ℝ) • (X -ᵥ Ω) +ᵥ Ω := by rfl

/-- First vertex on side $BC$ of the hexagon formed by $\triangle ABC$ and its central
reflection across $\Omega = \mathrm{bary}_{A,B,C}(p(q+r), q(r+p), r(p+q))$. -/
noncomputable def centralReflectionHexA₁ {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (A B C : P) (p q r : ℝ) : P :=
  baryPoint A B C 0 (q * (r + p)) (r * p)

/-- Second vertex on side $BC$ of the central-reflection hexagon. -/
noncomputable def centralReflectionHexA₂ {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (A B C : P) (p q r : ℝ) : P :=
  baryPoint A B C 0 (p * q) (r * (p + q))

/-- First vertex on side $CA$ of the central-reflection hexagon. -/
noncomputable def centralReflectionHexB₁ {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (A B C : P) (p q r : ℝ) : P :=
  baryPoint A B C (p * (q + r)) 0 (q * r)

/-- Second vertex on side $CA$ of the central-reflection hexagon. -/
noncomputable def centralReflectionHexB₂ {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (A B C : P) (p q r : ℝ) : P :=
  baryPoint A B C (p * q) 0 (r * (p + q))

/-- First vertex on side $AB$ of the central-reflection hexagon. -/
noncomputable def centralReflectionHexC₁ {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (A B C : P) (p q r : ℝ) : P :=
  baryPoint A B C (p * (q + r)) (q * r) 0

/-- Second vertex on side $AB$ of the central-reflection hexagon. -/
noncomputable def centralReflectionHexC₂ {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] (A B C : P) (p q r : ℝ) : P :=
  baryPoint A B C (r * p) (q * (r + p)) 0

/-- Symmetric $3 \times 3$ barycentric matrix of the circumscribed ellipse $\Gamma$ of the
central-reflection hexagon `[H_{A₁} H_{A₂} H_{C₁} H_{C₂} H_{B₂} H_{B₁}]` (`main.tex:376-377`). -/
noncomputable def centralReflectionCircumconicBaryMatrix (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![q ^ 2 * r ^ 2 * (r + p) * (p + q),
        -(1 / 2 : ℝ) * p * q * r * (p + q) * (r ^ 2 + (q + r) * (r + p)),
        -(1 / 2 : ℝ) * p * q * r * (r + p) * (q ^ 2 + (p + q) * (q + r))],
      ![-(1 / 2 : ℝ) * p * q * r * (p + q) * (r ^ 2 + (q + r) * (r + p)),
        r ^ 2 * p ^ 2 * (q + r) * (p + q),
        -(1 / 2 : ℝ) * p * q * r * (q + r) * (p ^ 2 + (r + p) * (p + q))],
      ![-(1 / 2 : ℝ) * p * q * r * (r + p) * (q ^ 2 + (p + q) * (q + r)),
        -(1 / 2 : ℝ) * p * q * r * (q + r) * (p ^ 2 + (r + p) * (p + q)),
        p ^ 2 * q ^ 2 * (q + r) * (r + p)]]

/-- Projective $3 \times 3$ matrix of the circumscribed ellipse $\Gamma$ of the central-reflection
hexagon in $\mathbb{R}^2$. -/
noncomputable def centralReflectionCircumconicProjMatrix {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (baryBasisMatrix h)⁻¹ᵀ * centralReflectionCircumconicBaryMatrix p q r * (baryBasisMatrix h)⁻¹

private lemma centralReflectionCircumconicBaryMatrix_isSymm (p q r : ℝ) :
    (centralReflectionCircumconicBaryMatrix p q r).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `centralReflectionCircumconicProjMatrix h p q r` is symmetric. -/
theorem centralReflectionCircumconicProjMatrix_isSymm {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (p q r : ℝ) :
    (centralReflectionCircumconicProjMatrix h p q r).IsSymm := by
  rw [centralReflectionCircumconicProjMatrix, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, transpose_transpose,
    (centralReflectionCircumconicBaryMatrix_isSymm p q r).eq]
  simp only [Matrix.mul_assoc]

/-- The circumellipse $\Gamma$ of the central-reflection hexagon passes through all six hexagon
vertices and is centered at $\Omega = \mathrm{bary}_{A,B,C}(p(q+r), q(r+p), r(p+q))$
(`main.tex:376-377`). -/
theorem centralReflectionCircumconic_vertices_and_center {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q + r ≠ 0) (hrp : r + p ≠ 0) (hpq : p + q ≠ 0)
    (hsteiner : p * q + q * r + r * p ≠ 0) :
    IsOnConic (centralReflectionCircumconicProjMatrix h p q r)
      (affineToProj (centralReflectionHexA₁ A B C p q r)) ∧
    IsOnConic (centralReflectionCircumconicProjMatrix h p q r)
      (affineToProj (centralReflectionHexA₂ A B C p q r)) ∧
    IsOnConic (centralReflectionCircumconicProjMatrix h p q r)
      (affineToProj (centralReflectionHexB₁ A B C p q r)) ∧
    IsOnConic (centralReflectionCircumconicProjMatrix h p q r)
      (affineToProj (centralReflectionHexB₂ A B C p q r)) ∧
    IsOnConic (centralReflectionCircumconicProjMatrix h p q r)
      (affineToProj (centralReflectionHexC₁ A B C p q r)) ∧
    IsOnConic (centralReflectionCircumconicProjMatrix h p q r)
      (affineToProj (centralReflectionHexC₂ A B C p q r)) ∧
    IsConicCenter (centralReflectionCircumconicProjMatrix h p q r)
      (baryPoint A B C (p * (q + r)) (q * (r + p)) (r * (p + q))) := by
  let T := baryBasisMatrix h
  have hTinv : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr (baryBasisMatrix_det_ne_zero h))
  have hon_bary : ∀ x y z : ℝ, x + y + z ≠ 0 →
      dotProduct ![x, y, z] ((centralReflectionCircumconicBaryMatrix p q r).mulVec ![x, y, z]) = 0 →
      IsOnConic (centralReflectionCircumconicProjMatrix h p q r)
        (affineToProj (baryPoint A B C x y z)) := fun x y z hs hq0 ↦ by
    rw [← isOnConic_smul_iff hs, ← baryToProj_eq_smul_affineToProj h hs, baryToProj_def,
      isOnConic_mulVec, centralReflectionCircumconicProjMatrix]
    have hTt : Tᵀ * T⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hTinv, Matrix.transpose_one]
    have hmat : Tᵀ * (T⁻¹ᵀ * centralReflectionCircumconicBaryMatrix p q r * T⁻¹) * T =
        centralReflectionCircumconicBaryMatrix p q r := by
      calc Tᵀ * (T⁻¹ᵀ * centralReflectionCircumconicBaryMatrix p q r * T⁻¹) * T
          = (Tᵀ * T⁻¹ᵀ) * centralReflectionCircumconicBaryMatrix p q r * (T⁻¹ * T) := by
              simp only [Matrix.mul_assoc]
        _ = centralReflectionCircumconicBaryMatrix p q r := by
              rw [hTt, hTinv, Matrix.one_mul, Matrix.mul_one]
    rw [hmat, isOnConic_iff, hq0]
  have hs1 : (0 : ℝ) + q * (r + p) + r * p ≠ 0 := by
    have : (0 : ℝ) + q * (r + p) + r * p = p * q + q * r + r * p := by ring
    rwa [this]
  have hs2 : (0 : ℝ) + p * q + r * (p + q) ≠ 0 := by
    have : (0 : ℝ) + p * q + r * (p + q) = p * q + q * r + r * p := by ring
    rwa [this]
  have hs3 : p * (q + r) + 0 + q * r ≠ 0 := by
    have : p * (q + r) + 0 + q * r = p * q + q * r + r * p := by ring
    rwa [this]
  have hs4 : p * q + 0 + r * (p + q) ≠ 0 := by
    have : p * q + 0 + r * (p + q) = p * q + q * r + r * p := by ring
    rwa [this]
  have hs5 : p * (q + r) + q * r + 0 ≠ 0 := by
    have : p * (q + r) + q * r + 0 = p * q + q * r + r * p := by ring
    rwa [this]
  have hs6 : r * p + q * (r + p) + 0 ≠ 0 := by
    have : r * p + q * (r + p) + 0 = p * q + q * r + r * p := by ring
    rwa [this]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hon_bary _ _ _ hs1 (by
      simp [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring)
  · exact hon_bary _ _ _ hs2 (by
      simp [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring)
  · exact hon_bary _ _ _ hs3 (by
      simp [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring)
  · exact hon_bary _ _ _ hs4 (by
      simp [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring)
  · exact hon_bary _ _ _ hs5 (by
      simp [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring)
  · exact hon_bary _ _ _ hs6 (by
      simp [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three]; ring)
  · have hwsum : p * (q + r) + q * (r + p) + r * (p + q) = 2 * (p * q + q * r + r * p) := by ring
    have hwsum_ne : p * (q + r) + q * (r + p) + r * (p + q) ≠ 0 := by
      rw [hwsum]; exact mul_ne_zero two_ne_zero hsteiner
    have hbary_mul : (centralReflectionCircumconicBaryMatrix p q r).mulVec
        ![p * (q + r), q * (r + p), r * (p + q)] =
        (-(1 / 2 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) * (p * q + q * r + r * p)) •
          ![1, 1, 1] := by
      ext i; fin_cases i <;>
        simp [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct,
          Fin.sum_univ_three] <;> ring
    have h1 := congrArg ((centralReflectionCircumconicProjMatrix h p q r).mulVec)
      (baryToProj_eq_smul_affineToProj h hwsum_ne)
    have hconj : (centralReflectionCircumconicProjMatrix h p q r).mulVec
        (baryToProj h (p * (q + r)) (q * (r + p)) (r * (p + q))) =
        (-(1 / 2 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) * (p * q + q * r + r * p)) •
          baryLineToProj h 1 1 1 := by
      rw [centralReflectionCircumconicProjMatrix, baryToProj_def, baryLineToProj_def]
      change (T⁻¹ᵀ * centralReflectionCircumconicBaryMatrix p q r * T⁻¹).mulVec
        (T.mulVec ![p * (q + r), q * (r + p), r * (p + q)]) =
        (-(1 / 2 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) * (p * q + q * r + r * p)) •
          T⁻¹ᵀ.mulVec ![1, 1, 1]
      simp only [mulVec_mulVec, Matrix.mul_assoc, hTinv, Matrix.mul_one]
      rw [← mulVec_mulVec, hbary_mul, mulVec_smul]
    rw [mulVec_smul, hconj, baryLineToProj_one_one_one, hwsum] at h1
    rw [isConicCenter_iff]
    refine ⟨-(1 / 4 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q), ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (by norm_num) hp) hq) hr) hqr) hrp) hpq
    · have h2 := congrArg (fun v : Fin 3 → ℝ ↦ (2 * (p * q + q * r + r * p))⁻¹ • v) h1
      simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hsteiner), one_smul] at h2
      rw [← h2]; congr 1
      have h1' : (2 * (p * q + q * r + r * p))⁻¹ *
          (-(1 / 2 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) * (p * q + q * r + r * p)) =
          (-(1 / 4 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q)) *
            ((2 * (p * q + q * r + r * p))⁻¹ * (2 * (p * q + q * r + r * p))) := by ring
      rw [h1', inv_mul_cancel₀ (mul_ne_zero two_ne_zero hsteiner), mul_one]

private noncomputable def affineEquivProjMatrix
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![e.linear !₂[1, 0] 0, e.linear !₂[0, 1] 0, e 0 0],
      ![e.linear !₂[1, 0] 1, e.linear !₂[0, 1] 1, e 0 1],
      ![0, 0, 1]]

private lemma affineEquivProjMatrix_mulVec
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (X : EuclideanSpace ℝ (Fin 2)) :
    (affineEquivProjMatrix e).mulVec (affineToProj X) = affineToProj (e X) := by
  have hX : X = X 0 • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      X 1 • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> simp
  have heX : e X = X 0 • e.linear !₂[1, 0] + X 1 • e.linear !₂[0, 1] + e 0 := by
    have hmap := e.map_vadd 0 X
    rw [vadd_eq_add, add_zero] at hmap
    rw [hmap]; nth_rw 1 [hX]; rw [map_add, map_smul, map_smul, vadd_eq_add]
  ext i; fin_cases i
  · simp [affineEquivProjMatrix, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three,
      heX]; ring
  · simp [affineEquivProjMatrix, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three,
      heX]; ring
  · simp [affineEquivProjMatrix, affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three]

private lemma affineEquivProjMatrix_det_ne_zero
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    (affineEquivProjMatrix e).det ≠ 0 := by
  intro hdet
  have h0 : (affineEquivProjMatrix e).det =
      e.linear !₂[1, 0] 0 * e.linear !₂[0, 1] 1 - e.linear !₂[1, 0] 1 * e.linear !₂[0, 1] 0 := by
    rw [affineEquivProjMatrix, det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val]; ring
  rw [h0] at hdet
  have hker : ∀ j : Fin 2, e.linear ((e.linear !₂[0, 1] j) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
      (-(e.linear !₂[1, 0] j)) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) = 0 := by
    intro j
    rw [map_add, map_smul, map_smul]
    ext i; fin_cases j <;> fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]; ring
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.zero_apply]; linear_combination -hdet
    · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.zero_apply]; linear_combination hdet
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]; ring
  have hu0 : e.linear !₂[0, 1] = 0 := by
    ext j
    have hv := e.linear.injective ((hker j).trans (map_zero _).symm)
    simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hv
  have hv2 : (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = 0 :=
    e.linear.injective (hu0.trans (map_zero _).symm)
  exact one_ne_zero (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hv2)

private noncomputable def translationProjMatrix' (O : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, O 0], ![0, 1, O 1], ![0, 0, 1]]

private lemma translationProjMatrix'_mulVec (O X : EuclideanSpace ℝ (Fin 2)) :
    (translationProjMatrix' O).mulVec (affineToProj (X - O)) = affineToProj X := by
  ext i; fin_cases i <;>
    simp [translationProjMatrix', affineToProj_def, mulVec, dotProduct, Fin.sum_univ_three]

private lemma centralReflection_bary_center_val {p q r : ℝ}
    (hsteiner : p * q + q * r + r * p ≠ 0) :
    let s := p * q + q * r + r * p
    dotProduct ![p * (q + r) / (2 * s), q * (r + p) / (2 * s), r * (p + q) / (2 * s)]
      ((centralReflectionCircumconicBaryMatrix p q r).mulVec
        ![p * (q + r) / (2 * s), q * (r + p) / (2 * s), r * (p + q) / (2 * s)]) =
    -(1 / 4 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) := by
  intro s
  have hc0 : ![p * (q + r) / (2 * s), q * (r + p) / (2 * s), r * (p + q) / (2 * s)] =
      (2 * s)⁻¹ • ![p * (q + r), q * (r + p), r * (p + q)] := by
    ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  rw [hc0, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hpoly : dotProduct ![p * (q + r), q * (r + p), r * (p + q)]
      ((centralReflectionCircumconicBaryMatrix p q r).mulVec
        ![p * (q + r), q * (r + p), r * (p + q)]) =
      -(p * q * r * (q + r) * (r + p) * (p + q) * s ^ 2) := by
    dsimp [s]
    simp only [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val]
    ring
  rw [hpoly]
  have hs : s ≠ 0 := hsteiner
  field_simp [hs]
  ring

private lemma centralReflection_bary_shift_and_pos {p q r dx dy : ℝ}
    (hpq_pos : 0 < p * q) (hqr_pos : 0 < q * r) (hrp_pos : 0 < r * p)
    (_hpqr : p + q + r ≠ 0) (hdxy : ¬ (dx = 0 ∧ dy = 0)) :
    let s := p * q + q * r + r * p
    0 < dotProduct ![p * (q + r) / (2 * s) + dx, q * (r + p) / (2 * s) + dy,
          r * (p + q) / (2 * s) + -(dx + dy)]
        ((centralReflectionCircumconicBaryMatrix p q r).mulVec
          ![p * (q + r) / (2 * s) + dx, q * (r + p) / (2 * s) + dy,
            r * (p + q) / (2 * s) + -(dx + dy)]) -
      (-(1 / 4 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q)) := by
  intro s
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq_pos.ne'
  have hr : r ≠ 0 := right_ne_zero_of_mul hqr_pos.ne'
  have hq_rp_pos : 0 < q * (r + p) := by
    have : q * (r + p) = q * r + p * q := by ring
    linarith only [this, hpq_pos, hqr_pos]
  have hsteiner_pos : 0 < s := by dsimp [s]; linarith only [hpq_pos, hqr_pos, hrp_pos]
  have hsteiner : s ≠ 0 := hsteiner_pos.ne'
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hsteiner
  have hdiff : dotProduct ![p * (q + r) / (2 * s) + dx, q * (r + p) / (2 * s) + dy,
        r * (p + q) / (2 * s) + -(dx + dy)]
      ((centralReflectionCircumconicBaryMatrix p q r).mulVec
        ![p * (q + r) / (2 * s) + dx, q * (r + p) / (2 * s) + dy,
          r * (p + q) / (2 * s) + -(dx + dy)]) -
      (-(1 / 4 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q)) =
    dotProduct ![dx, dy, -(dx + dy)]
      ((centralReflectionCircumconicBaryMatrix p q r).mulVec ![dx, dy, -(dx + dy)]) := by
    let c0 : Fin 3 → ℝ :=
      ![p * (q + r) / (2 * s), q * (r + p) / (2 * s), r * (p + q) / (2 * s)]
    let d : Fin 3 → ℝ := ![dx, dy, -(dx + dy)]
    have hsplit : ![p * (q + r) / (2 * s) + dx, q * (r + p) / (2 * s) + dy,
        r * (p + q) / (2 * s) + -(dx + dy)] = c0 + d := by
      ext i; fin_cases i <;> rfl
    have hcenter_val : dotProduct c0 ((centralReflectionCircumconicBaryMatrix p q r).mulVec c0) =
        -(1 / 4 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) :=
      centralReflection_bary_center_val hsteiner
    have hpol0 : (centralReflectionCircumconicBaryMatrix p q r).mulVec
        ![p * (q + r), q * (r + p), r * (p + q)] =
        (-(1 / 2 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) * s) • ![1, 1, 1] := by
      dsimp [s]
      ext i; fin_cases i <;>
        simp [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three,
          Matrix.cons_val] <;> ring
    have hc0_eq : c0 = (2 * s)⁻¹ • ![p * (q + r), q * (r + p), r * (p + q)] := by
      ext i; fin_cases i <;> simp [c0, div_eq_mul_inv, mul_comm]
    have hcross : dotProduct d ((centralReflectionCircumconicBaryMatrix p q r).mulVec c0) = 0 := by
      rw [hc0_eq, mulVec_smul, hpol0, smul_smul, dotProduct_smul]
      have hd1 : dotProduct d ![1, 1, 1] = 0 := by
        simp [d, dotProduct, Fin.sum_univ_three]
      rw [hd1, smul_zero]
    have hsym_cross : dotProduct c0 ((centralReflectionCircumconicBaryMatrix p q r).mulVec d) =
        dotProduct d ((centralReflectionCircumconicBaryMatrix p q r).mulVec c0) := by
      have hsym : (centralReflectionCircumconicBaryMatrix p q r)ᵀ =
          centralReflectionCircumconicBaryMatrix p q r := by
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      calc dotProduct c0 ((centralReflectionCircumconicBaryMatrix p q r).mulVec d)
          = dotProduct (vecMul c0 (centralReflectionCircumconicBaryMatrix p q r)) d :=
              dotProduct_mulVec _ _ _
        _ = dotProduct ((centralReflectionCircumconicBaryMatrix p q r)ᵀ.mulVec c0) d := by
              rw [mulVec_transpose]
        _ = dotProduct ((centralReflectionCircumconicBaryMatrix p q r).mulVec c0) d := by
              rw [hsym]
        _ = dotProduct d ((centralReflectionCircumconicBaryMatrix p q r).mulVec c0) :=
              dotProduct_comm _ _
    rw [hsplit, mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hcenter_val, hsym_cross, hcross]
    ring
  rw [hdiff]
  let A0 := q * (r + p) * s ^ 2
  let B0 := p * q * s ^ 2
  let C0 := p * (q + r) * s ^ 2
  have hexp : dotProduct ![dx, dy, -(dx + dy)]
        ((centralReflectionCircumconicBaryMatrix p q r).mulVec ![dx, dy, -(dx + dy)]) =
      A0 * dx ^ 2 + 2 * B0 * dx * dy + C0 * dy ^ 2 := by
    dsimp [A0, B0, C0, s]
    simp only [centralReflectionCircumconicBaryMatrix, mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hA0_pos : 0 < A0 := mul_pos hq_rp_pos (sq_pos_of_ne_zero hsteiner)
  have hdisc_eq : A0 * C0 - B0 ^ 2 = p * q * r * (p + q + r) * s ^ 4 := by
    dsimp [A0, B0, C0, s]; ring
  have hdisc_pos : 0 < A0 * C0 - B0 ^ 2 := by
    rw [hdisc_eq]
    have hr_pqr : 0 < r * (p + q + r) := by
      have h1 : r * (p + q + r) = r ^ 2 + q * r + r * p := by ring
      have h2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
      linarith only [h1, h2, hqr_pos, hrp_pos]
    have hprod : p * q * r * (p + q + r) * s ^ 4 =
        (p * q) * (r * (p + q + r)) * s ^ 4 := by ring
    rw [hprod]
    exact mul_pos (mul_pos hpq_pos hr_pqr) (pow_pos hsteiner_pos 4)
  have hsq_id : A0 * (A0 * dx ^ 2 + 2 * B0 * dx * dy + C0 * dy ^ 2) =
      (A0 * dx + B0 * dy) ^ 2 + (A0 * C0 - B0 ^ 2) * dy ^ 2 := by ring
  have hpos_prod : 0 < A0 * (A0 * dx ^ 2 + 2 * B0 * dx * dy + C0 * dy ^ 2) := by
    rw [hsq_id]
    by_cases hdy0 : dy = 0
    · have hdx_ne : dx ≠ 0 := fun hdx0 ↦ hdxy ⟨hdx0, hdy0⟩
      rw [hdy0]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact sq_pos_of_ne_zero (mul_ne_zero hA0_pos.ne' hdx_ne)
    · have h1 : 0 ≤ (A0 * dx + B0 * dy) ^ 2 := sq_nonneg _
      have h2 : 0 < (A0 * C0 - B0 ^ 2) * dy ^ 2 := mul_pos hdisc_pos (sq_pos_of_ne_zero hdy0)
      linarith only [h1, h2]
  rw [hexp]
  exact (mul_pos_iff_of_pos_left hA0_pos).mp hpos_prod

private noncomputable def positive_definite_quad_cholesky {q00 q01 q11 c : ℝ}
    (hq00_pos : 0 < q00) (hdetQ_pos : 0 < q00 * q11 - q01 ^ 2) (hc_pos : 0 < c) :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let α := Real.sqrt (q00 / c)
  let β := q01 / Real.sqrt (q00 * c)
  let γ := Real.sqrt ((q00 * q11 - q01 ^ 2) / (q00 * c))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hq00_pos hc_pos)
  have hγ_pos : 0 < γ := Real.sqrt_pos.mpr (div_pos hdetQ_pos (mul_pos hq00_pos hc_pos))
  { toFun := fun u ↦ !₂[α * u 0 + β * u 1, γ * u 1]
    map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun k u ↦ by ext i; fin_cases i <;> simp <;> ring
    invFun := fun w ↦ !₂[α⁻¹ * (w 0 - β * γ⁻¹ * w 1), γ⁻¹ * w 1]
    left_inv := fun u ↦ by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hα_pos.ne', hγ_pos.ne']; ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hγ_pos.ne']
    right_inv := fun w ↦ by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        field_simp [hα_pos.ne', hγ_pos.ne']; ring
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        field_simp [hγ_pos.ne'] }

private lemma positive_definite_quad_cholesky_norm_sq {q00 q01 q11 c : ℝ}
    (hq00_pos : 0 < q00) (hdetQ_pos : 0 < q00 * q11 - q01 ^ 2) (hc_pos : 0 < c)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖positive_definite_quad_cholesky hq00_pos hdetQ_pos hc_pos u‖ ^ 2 =
      (q00 * u 0 ^ 2 + 2 * q01 * u 0 * u 1 + q11 * u 1 ^ 2) / c := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, positive_definite_quad_cholesky,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hα2 : Real.sqrt (q00 / c) ^ 2 = q00 / c :=
    Real.sq_sqrt (div_nonneg hq00_pos.le hc_pos.le)
  have hβ2 : (q01 / Real.sqrt (q00 * c)) ^ 2 = q01 ^ 2 / (q00 * c) := by
    rw [div_pow, Real.sq_sqrt (mul_nonneg hq00_pos.le hc_pos.le)]
  have hαβ : Real.sqrt (q00 / c) * (q01 / Real.sqrt (q00 * c)) = q01 / c := by
    have hsq : Real.sqrt (q00 / c) * (q01 / Real.sqrt (q00 * c)) =
        q01 * (Real.sqrt q00 / Real.sqrt c) / (Real.sqrt q00 * Real.sqrt c) := by
      rw [Real.sqrt_div hq00_pos.le, Real.sqrt_mul hq00_pos.le]; ring
    rw [hsq]
    have hsq_c : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc_pos.le
    have hsq_q : Real.sqrt q00 ≠ 0 := (Real.sqrt_pos.mpr hq00_pos).ne'
    have hsq_cn : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    field_simp [hsq_q, hsq_cn]; rw [hsq_c]
  have hγ2 : Real.sqrt ((q00 * q11 - q01 ^ 2) / (q00 * c)) ^ 2 =
      (q00 * q11 - q01 ^ 2) / (q00 * c) :=
    Real.sq_sqrt (div_nonneg hdetQ_pos.le (mul_nonneg hq00_pos.le hc_pos.le))
  have hexp : (Real.sqrt (q00 / c) * u 0 + q01 / Real.sqrt (q00 * c) * u 1) ^ 2 +
      (Real.sqrt ((q00 * q11 - q01 ^ 2) / (q00 * c)) * u 1) ^ 2 =
      Real.sqrt (q00 / c) ^ 2 * u 0 ^ 2 +
        2 * (Real.sqrt (q00 / c) * (q01 / Real.sqrt (q00 * c))) * u 0 * u 1 +
        ((q01 / Real.sqrt (q00 * c)) ^ 2 +
          Real.sqrt ((q00 * q11 - q01 ^ 2) / (q00 * c)) ^ 2) * u 1 ^ 2 := by ring
  rw [hexp, hα2, hαβ, hβ2, hγ2]
  field_simp [hq00_pos.ne', hc_pos.ne']; ring

private lemma unit_circle_hexagon_orthic_weights {A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (he : AffineIndependent ℝ ![A', B', C']) {p q r : ℝ}
    (hpq_pos : 0 < p * q) (hqr_pos : 0 < q * r) (hrp_pos : 0 < r * p)
    (_hpqr : p + q + r ≠ 0)
    (hHA1_u : ‖baryPoint A' B' C' 0 (q * (r + p)) (r * p)‖ ^ 2 = 1)
    (hHA2_u : ‖baryPoint A' B' C' 0 (p * q) (r * (p + q))‖ ^ 2 = 1)
    (hHB1_u : ‖baryPoint A' B' C' (p * (q + r)) 0 (q * r)‖ ^ 2 = 1)
    (hHB2_u : ‖baryPoint A' B' C' (p * q) 0 (r * (p + q))‖ ^ 2 = 1)
    (hHC1_u : ‖baryPoint A' B' C' (p * (q + r)) (q * r) 0‖ ^ 2 = 1)
    (hHC2_u : ‖baryPoint A' B' C' (r * p) (q * (r + p)) 0‖ ^ 2 = 1) :
    IsNonRightTriangle A' B' C' ∧
    baryPoint A' B' C' (p * (q + r)) (q * (r + p)) (r * (p + q)) =
      symmedianPoint A' B' C' ∧
    baryPoint A' B' C' p q r = baryOrthocenter A' B' C' ∧
    ∃ mu : ℝ, mu ≠ 0 ∧
      p = mu * (innerFactorB A' B' C' * innerFactorC A' B' C') ∧
      q = mu * (innerFactorC A' B' C' * innerFactorA A' B' C') ∧
      r = mu * (innerFactorA A' B' C' * innerFactorB A' B' C') := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq_pos.ne'
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq_pos.ne'
  have hr : r ≠ 0 := right_ne_zero_of_mul hqr_pos.ne'
  have hr_pq_pos : 0 < r * (p + q) := by
    have : r * (p + q) = r * p + q * r := by ring
    rw [this]; linarith only [hrp_pos, hqr_pos]
  set s := p * q + q * r + r * p
  have hs_ne : s ≠ 0 := by dsimp [s]; linarith only [hpq_pos, hqr_pos, hrp_pos]
  have hpow_BC : ∀ y z : ℝ, y + z = s → ‖baryPoint A' B' C' 0 y z‖ ^ 2 = 1 →
      y / s * ‖B'‖ ^ 2 + z / s * ‖C'‖ ^ 2 - (y / s) * (z / s) * ‖B' - C'‖ ^ 2 = 1 := by
    intro y z hyz h1
    have hb := baryPoint_vsub_right A' B' C' 0 (u := 0) (v := y) (w := z)
      (by rw [zero_add, hyz]; exact hs_ne)
    simp only [vsub_eq_sub, sub_zero, mul_zero, zero_smul, zero_add] at hb
    rw [hyz] at hb
    have hnorm := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) hb
    rw [h1] at hnorm
    have hpol : ‖(s⁻¹ * y) • B' + (s⁻¹ * z) • C'‖ ^ 2 =
        (s⁻¹ * y) ^ 2 * ‖B'‖ ^ 2 + 2 * (s⁻¹ * y) * (s⁻¹ * z) * inner ℝ B' C' +
          (s⁻¹ * z) ^ 2 * ‖C'‖ ^ 2 := by
      simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have h1' : (s⁻¹ * y) ^ 2 * ‖B'‖ ^ 2 + 2 * (s⁻¹ * y) * (s⁻¹ * z) * inner ℝ B' C' +
        (s⁻¹ * z) ^ 2 * ‖C'‖ ^ 2 = 1 := by
      rw [← hpol, ← hnorm]
    have h2' : ‖B' - C'‖ ^ 2 = ‖B'‖ ^ 2 - 2 * inner ℝ B' C' + ‖C'‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have hsum1 : s⁻¹ * y + s⁻¹ * z = 1 := by
      rw [← mul_add, hyz, inv_mul_cancel₀ hs_ne]
    simp only [div_eq_mul_inv]
    dsimp [s] at h1' hsum1 ⊢
    ring_nf at h1' hsum1 ⊢
    linear_combination h1' - ((p * q + p * r + q * r)⁻¹ * y) *
      ((p * q + p * r + q * r)⁻¹ * z) * h2' -
      (((p * q + p * r + q * r)⁻¹ * y) * ‖B'‖ ^ 2 +
        ((p * q + p * r + q * r)⁻¹ * z) * ‖C'‖ ^ 2) * hsum1
  have hpow_CA : ∀ x z : ℝ, x + z = s → ‖baryPoint A' B' C' x 0 z‖ ^ 2 = 1 →
      x / s * ‖A'‖ ^ 2 + z / s * ‖C'‖ ^ 2 - (x / s) * (z / s) * ‖A' - C'‖ ^ 2 = 1 := by
    intro x z hxz h1
    have hb := baryPoint_vsub_right A' B' C' 0 (u := x) (v := 0) (w := z)
      (by rw [add_zero, hxz]; exact hs_ne)
    simp only [vsub_eq_sub, sub_zero, mul_zero, zero_smul, add_zero] at hb
    rw [hxz] at hb
    have hnorm := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2) hb
    rw [h1] at hnorm
    have hpol : ‖(s⁻¹ * x) • A' + (s⁻¹ * z) • C'‖ ^ 2 =
        (s⁻¹ * x) ^ 2 * ‖A'‖ ^ 2 + 2 * (s⁻¹ * x) * (s⁻¹ * z) * inner ℝ A' C' +
          (s⁻¹ * z) ^ 2 * ‖C'‖ ^ 2 := by
      simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have h1' : (s⁻¹ * x) ^ 2 * ‖A'‖ ^ 2 + 2 * (s⁻¹ * x) * (s⁻¹ * z) * inner ℝ A' C' +
        (s⁻¹ * z) ^ 2 * ‖C'‖ ^ 2 = 1 := by
      rw [← hpol, ← hnorm]
    have h2' : ‖A' - C'‖ ^ 2 = ‖A'‖ ^ 2 - 2 * inner ℝ A' C' + ‖C'‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have hsum1 : s⁻¹ * x + s⁻¹ * z = 1 := by
      rw [← mul_add, hxz, inv_mul_cancel₀ hs_ne]
    simp only [div_eq_mul_inv]
    dsimp [s] at h1' hsum1 ⊢
    ring_nf at h1' hsum1 ⊢
    linear_combination h1' - ((p * q + p * r + q * r)⁻¹ * x) *
      ((p * q + p * r + q * r)⁻¹ * z) * h2' -
      (((p * q + p * r + q * r)⁻¹ * x) * ‖A'‖ ^ 2 +
        ((p * q + p * r + q * r)⁻¹ * z) * ‖C'‖ ^ 2) * hsum1
  have hpow_AB : ∀ x y : ℝ, x + y = s → ‖baryPoint A' B' C' x y 0‖ ^ 2 = 1 →
      x / s * ‖A'‖ ^ 2 + y / s * ‖B'‖ ^ 2 - (x / s) * (y / s) * ‖A' - B'‖ ^ 2 = 1 := by
    intro x y hxy h1
    have hb := baryPoint_vsub_right A' B' C' 0 (u := x) (v := y) (w := 0)
      (by rw [add_zero, hxy]; exact hs_ne)
    simp only [vsub_eq_sub, sub_zero, mul_zero, zero_smul, add_zero] at hb
    rw [hxy] at hb
    have hnorm := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ ‖u‖ ^ 2) hb
    rw [h1] at hnorm
    have hpol : ‖(s⁻¹ * x) • A' + (s⁻¹ * y) • B'‖ ^ 2 =
        (s⁻¹ * x) ^ 2 * ‖A'‖ ^ 2 + 2 * (s⁻¹ * x) * (s⁻¹ * y) * inner ℝ A' B' +
          (s⁻¹ * y) ^ 2 * ‖B'‖ ^ 2 := by
      simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have h1' : (s⁻¹ * x) ^ 2 * ‖A'‖ ^ 2 + 2 * (s⁻¹ * x) * (s⁻¹ * y) * inner ℝ A' B' +
        (s⁻¹ * y) ^ 2 * ‖B'‖ ^ 2 = 1 := by
      rw [← hpol, ← hnorm]
    have h2' : ‖A' - B'‖ ^ 2 = ‖A'‖ ^ 2 - 2 * inner ℝ A' B' + ‖B'‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have hsum1 : s⁻¹ * x + s⁻¹ * y = 1 := by
      rw [← mul_add, hxy, inv_mul_cancel₀ hs_ne]
    simp only [div_eq_mul_inv]
    dsimp [s] at h1' hsum1 ⊢
    ring_nf at h1' hsum1 ⊢
    linear_combination h1' - ((p * q + p * r + q * r)⁻¹ * x) *
      ((p * q + p * r + q * r)⁻¹ * y) * h2' -
      (((p * q + p * r + q * r)⁻¹ * x) * ‖A'‖ ^ 2 +
        ((p * q + p * r + q * r)⁻¹ * y) * ‖B'‖ ^ 2) * hsum1
  have eB1 := hpow_CA (p * (q + r)) (q * r) (by dsimp [s]; ring) hHB1_u
  have eB2 := hpow_CA (p * q) (r * (p + q)) (by dsimp [s]; ring) hHB2_u
  have eC1 := hpow_AB (p * (q + r)) (q * r) (by dsimp [s]; ring) hHC1_u
  have eC2 := hpow_AB (r * p) (q * (r + p)) (by dsimp [s]; ring) hHC2_u
  have eA1 := hpow_BC (q * (r + p)) (r * p) (by dsimp [s]; ring) hHA1_u
  have eA2 := hpow_BC (p * q) (r * (p + q)) (by dsimp [s]; ring) hHA2_u
  have hrel_AB_AC : q * (r + p) * ‖A' - B'‖ ^ 2 = r * (p + q) * ‖A' - C'‖ ^ 2 := by
    have hB_eq : ‖A'‖ ^ 2 - 1 = (q * r * r * (p + q)) / s ^ 2 * ‖A' - C'‖ ^ 2 := by
      field_simp [hs_ne] at eB1 eB2 ⊢
      apply mul_left_cancel₀ hp
      dsimp [s] at eB1 eB2 ⊢
      linear_combination (p + q) * eB1 - q * eB2
    have hC_eq : ‖A'‖ ^ 2 - 1 = (q * r * q * (r + p)) / s ^ 2 * ‖A' - B'‖ ^ 2 := by
      field_simp [hs_ne] at eC1 eC2 ⊢
      apply mul_left_cancel₀ hp
      dsimp [s] at eC1 eC2 ⊢
      linear_combination (r + p) * eC1 - r * eC2
    have heq : (q * r * q * (r + p)) / s ^ 2 * ‖A' - B'‖ ^ 2 =
        (q * r * r * (p + q)) / s ^ 2 * ‖A' - C'‖ ^ 2 := hC_eq.symm.trans hB_eq
    have hqr_s2 : (q * r) / s ^ 2 ≠ 0 := div_ne_zero hqr_pos.ne' (pow_ne_zero 2 hs_ne)
    have hmul : ((q * r) / s ^ 2) *
        (q * (r + p) * ‖A' - B'‖ ^ 2 - r * (p + q) * ‖A' - C'‖ ^ 2) = 0 := by
      linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hqr_s2)
  have hrel_BC_AB : p * (q + r) * ‖A' - B'‖ ^ 2 = r * (p + q) * ‖B' - C'‖ ^ 2 := by
    have hA_eq : ‖B'‖ ^ 2 - 1 = (r * p * r * (p + q)) / s ^ 2 * ‖B' - C'‖ ^ 2 := by
      field_simp [hs_ne] at eA1 eA2 ⊢
      apply mul_left_cancel₀ hq
      dsimp [s] at eA1 eA2 ⊢
      linear_combination (p + q) * eA1 - p * eA2
    have hC_eq : ‖B'‖ ^ 2 - 1 = (r * p * p * (q + r)) / s ^ 2 * ‖A' - B'‖ ^ 2 := by
      field_simp [hs_ne] at eC1 eC2 ⊢
      apply mul_left_cancel₀ hq
      dsimp [s] at eC1 eC2 ⊢
      linear_combination (q + r) * eC2 - r * eC1
    have heq : (r * p * p * (q + r)) / s ^ 2 * ‖A' - B'‖ ^ 2 =
        (r * p * r * (p + q)) / s ^ 2 * ‖B' - C'‖ ^ 2 := hC_eq.symm.trans hA_eq
    have hrp_s2 : (r * p) / s ^ 2 ≠ 0 := div_ne_zero hrp_pos.ne' (pow_ne_zero 2 hs_ne)
    have hmul : ((r * p) / s ^ 2) *
        (p * (q + r) * ‖A' - B'‖ ^ 2 - r * (p + q) * ‖B' - C'‖ ^ 2) = 0 := by
      linear_combination heq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hrp_s2)
  set a2 := ‖B' -ᵥ C'‖ ^ 2; set b2 := ‖C' -ᵥ A'‖ ^ 2; set c2 := ‖A' -ᵥ B'‖ ^ 2
  have ha2_eq : a2 = ‖B' - C'‖ ^ 2 := rfl
  have hb2_eq : b2 = ‖A' - C'‖ ^ 2 := by
    rw [show b2 = ‖C' - A'‖ ^ 2 from rfl, norm_sub_rev]
  have hc2_eq : c2 = ‖A' - B'‖ ^ 2 := rfl
  rw [← hc2_eq, ← hb2_eq] at hrel_AB_AC
  rw [← hc2_eq, ← ha2_eq] at hrel_BC_AB
  have hc2_pos : 0 < c2 := by
    have hd := dist_sq_AB_pos he; rwa [dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) A' B'] at hd
  let lam := r * (p + q) / c2
  have hlam_pos : 0 < lam := div_pos hr_pq_pos hc2_pos
  have hp_qr : p * (q + r) = lam * a2 := by
    dsimp [lam]; field_simp [hc2_pos.ne']; linarith only [hrel_BC_AB]
  have hq_rp : q * (r + p) = lam * b2 := by
    dsimp [lam]; field_simp [hc2_pos.ne']; linarith only [hrel_AB_AC]
  have hr_pq : r * (p + q) = lam * c2 := by
    dsimp [lam]; field_simp [hc2_pos.ne']
  have heΩ_K : baryPoint A' B' C' (p * (q + r)) (q * (r + p)) (r * (p + q)) =
      symmedianPoint A' B' C' := by
    rw [hp_qr, hq_rp, hr_pq, symmedianPoint_def, ← baryPoint_smul A' B' C' hlam_pos.ne' a2 b2 c2]
  have hAB_tilde := innerFactorA_add_innerFactorB A' B' C'
  have hCA_tilde := innerFactorC_add_innerFactorA A' B' C'
  have hBC_tilde := innerFactorB_add_innerFactorC A' B' C'
  simp only [vsub_eq_sub] at hAB_tilde hCA_tilde hBC_tilde
  have hpq_lam : p * q = lam * innerFactorC A' B' C' := by
    dsimp [a2, b2, c2] at hp_qr hq_rp hr_pq
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    linear_combination hp_qr + hq_rp - hr_pq - lam * (hBC_tilde + hCA_tilde - hAB_tilde)
  have hqr_lam : q * r = lam * innerFactorA A' B' C' := by
    dsimp [a2, b2, c2] at hp_qr hq_rp hr_pq
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    linear_combination hq_rp + hr_pq - hp_qr - lam * (hCA_tilde + hAB_tilde - hBC_tilde)
  have hrp_lam : r * p = lam * innerFactorB A' B' C' := by
    dsimp [a2, b2, c2] at hp_qr hq_rp hr_pq
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
    linear_combination hr_pq + hp_qr - hq_rp - lam * (hAB_tilde + hBC_tilde - hCA_tilde)
  have hsC_pos : 0 < innerFactorC A' B' C' :=
    (mul_pos_iff_of_pos_left hlam_pos).mp (hpq_lam ▸ hpq_pos)
  have hsA_pos : 0 < innerFactorA A' B' C' :=
    (mul_pos_iff_of_pos_left hlam_pos).mp (hqr_lam ▸ hqr_pos)
  have hsB_pos : 0 < innerFactorB A' B' C' :=
    (mul_pos_iff_of_pos_left hlam_pos).mp (hrp_lam ▸ hrp_pos)
  have hnr_tilde : IsNonRightTriangle A' B' C' := by
    rw [isNonRightTriangle_def]; exact ⟨hsA_pos.ne', hsB_pos.ne', hsC_pos.ne'⟩
  let mu := lam ^ 2 / (p * q * r)
  have hmu_ne : mu ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hlam_pos.ne') (mul_ne_zero (mul_ne_zero hp hq) hr)
  have hp_orth : p = mu * (innerFactorB A' B' C' * innerFactorC A' B' C') := by
    dsimp [mu]; field_simp [hp, hq, hr]
    calc p ^ 2 * q * r = (r * p) * (p * q) := by ring
      _ = (lam * innerFactorB A' B' C') * (lam * innerFactorC A' B' C') := by rw [hrp_lam, hpq_lam]
      _ = lam ^ 2 * innerFactorB A' B' C' * innerFactorC A' B' C' := by ring
  have hq_orth : q = mu * (innerFactorC A' B' C' * innerFactorA A' B' C') := by
    dsimp [mu]; field_simp [hp, hq, hr]
    calc q ^ 2 * p * r = (p * q) * (q * r) := by ring
      _ = (lam * innerFactorC A' B' C') * (lam * innerFactorA A' B' C') := by rw [hpq_lam, hqr_lam]
      _ = lam ^ 2 * innerFactorC A' B' C' * innerFactorA A' B' C' := by ring
  have hr_orth : r = mu * (innerFactorA A' B' C' * innerFactorB A' B' C') := by
    dsimp [mu]; field_simp [hp, hq, hr]
    calc r ^ 2 * p * q = (q * r) * (r * p) := by ring
      _ = (lam * innerFactorA A' B' C') * (lam * innerFactorB A' B' C') := by rw [hqr_lam, hrp_lam]
      _ = lam ^ 2 * innerFactorA A' B' C' * innerFactorB A' B' C' := by ring
  have heP_H : baryPoint A' B' C' p q r = baryOrthocenter A' B' C' := by
    rw [hp_orth, hq_orth, hr_orth, baryOrthocenter_def, baryPoint_smul A' B' C' hmu_ne]
  exact ⟨hnr_tilde, heΩ_K, heP_H, mu, hmu_ne, hp_orth, hq_orth, hr_orth⟩

/-- **Lemma 5 (`\label{fig:ferramenta_hexagono}`, `main.tex:373-386`)**: For any inscribed
ellipse `inscribedConicProjMatrix h p q r` (`0 < p * q`, `0 < q * r`, `0 < r * p`,
`p + q + r ≠ 0`) with perspector $P = \mathrm{bary}_{A,B,C}(p, q, r)$ and center
$\Omega = \mathrm{bary}_{A,B,C}(p(q+r), q(r+p), r(p+q))$, there exists an affine equivalence
$e \colon \mathbb{R}^2 \simeqᵃ[\mathbb{R}] \mathbb{R}^2$ mapping the circumellipse $\Gamma$ of the
central-reflection hexagon onto the unit circle centered at $0$, $\Omega$ to the Lemoine point
`symmedianPoint (e A) (e B) (e C)`, $P$ to the orthocenter `baryOrthocenter (e A) (e B) (e C)`,
and the inscribed ellipse to the orthic conic of $\triangle (e A)(e B)(e C)$. -/
theorem exists_affineEquiv_inscribedEllipse_to_orthicConic {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hpq_pos : 0 < p * q) (hqr_pos : 0 < q * r) (hrp_pos : 0 < r * p)
    (hpqr : p + q + r ≠ 0) :
    ∃ (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
      (he : AffineIndependent ℝ ![e A, e B, e C]),
      IsNonRightTriangle (e A) (e B) (e C) ∧
      e (baryPoint A B C (p * (q + r)) (q * (r + p)) (r * (p + q))) =
        symmedianPoint (e A) (e B) (e C) ∧
      e (baryPoint A B C p q r) = baryOrthocenter (e A) (e B) (e C) ∧
      ∃ (E : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ),
        E.det ≠ 0 ∧ c ≠ 0 ∧
        (∀ X, E.mulVec (affineToProj X) = affineToProj (e X)) ∧
        E⁻¹ᵀ * inscribedConicProjMatrix h p q r * E⁻¹ = c • orthicConicProjMatrix he := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq_pos.ne'
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq_pos.ne'
  have hr : r ≠ 0 := right_ne_zero_of_mul hqr_pos.ne'
  have hp_qr_pos : 0 < p * (q + r) := by
    have : p * (q + r) = p * q + r * p := by ring
    rw [this]; linarith only [hpq_pos, hrp_pos]
  have hq_rp_pos : 0 < q * (r + p) := by
    have : q * (r + p) = q * r + p * q := by ring
    rw [this]; linarith only [hqr_pos, hpq_pos]
  have hr_pq_pos : 0 < r * (p + q) := by
    have : r * (p + q) = r * p + q * r := by ring
    rw [this]; linarith only [hrp_pos, hqr_pos]
  have hqr : q + r ≠ 0 := right_ne_zero_of_mul hp_qr_pos.ne'
  have hrp : r + p ≠ 0 := right_ne_zero_of_mul hq_rp_pos.ne'
  have hpq : p + q ≠ 0 := right_ne_zero_of_mul hr_pq_pos.ne'
  have hsteiner_pos : 0 < p * q + q * r + r * p := by linarith only [hpq_pos, hqr_pos, hrp_pos]
  have hsteiner : p * q + q * r + r * p ≠ 0 := hsteiner_pos.ne'
  set Ω := baryPoint A B C (p * (q + r)) (q * (r + p)) (r * (p + q))
  obtain ⟨hH1, hH2, hH3, hH4, hH5, hH6, hΩcenter⟩ :=
    centralReflectionCircumconic_vertices_and_center h hp hq hr hqr hrp hpq hsteiner
  let TΩ := translationProjMatrix' Ω
  let MΓ := centralReflectionCircumconicProjMatrix h p q r
  let M' := TΩᵀ * MΓ * TΩ
  have hM'sym : M'.IsSymm := by
    dsimp [M', MΓ]
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose,
      (centralReflectionCircumconicProjMatrix_isSymm h p q r).eq]
    simp only [Matrix.mul_assoc]
  rw [isConicCenter_def] at hΩcenter
  rcases hΩcenter with ⟨cΩ, hcΩ_ne, hΩc⟩
  have hTΩ0 : TΩ.mulVec ![0, 0, 1] = affineToProj Ω := by
    have h0 : affineToProj (Ω - Ω) = ![0, 0, 1] := by ext i; fin_cases i <;> simp
    rw [← h0]; exact translationProjMatrix'_mulVec Ω Ω
  have hTΩt : TΩᵀ.mulVec ![0, 0, 1] = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [TΩ, translationProjMatrix', mulVec, dotProduct, Fin.sum_univ_three]
  have hM'c : M'.mulVec ![0, 0, 1] = cΩ • ![0, 0, 1] := by
    calc (TΩᵀ * MΓ * TΩ).mulVec ![0, 0, 1]
        = TΩᵀ.mulVec (MΓ.mulVec (TΩ.mulVec ![0, 0, 1])) := by simp only [← mulVec_mulVec]
      _ = TΩᵀ.mulVec (cΩ • ![0, 0, 1]) := by rw [hTΩ0, hΩc]
      _ = cΩ • ![0, 0, 1] := by rw [mulVec_smul, hTΩt]
  have h02 : M' 0 2 = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hM'c 0
  have h12 : M' 1 2 = 0 := by simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hM'c 1
  have h22 : M' 2 2 = cΩ := by simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hM'c 2
  have h20 : M' 2 0 = 0 := (hM'sym.apply 2 0).symm.trans h02
  have h21 : M' 2 1 = 0 := (hM'sym.apply 2 1).symm.trans h12
  have h10 : M' 1 0 = M' 0 1 := hM'sym.apply 0 1
  set q00 := M' 0 0; set q01 := M' 0 1; set q11 := M' 1 1
  have hQ_eval : ∀ u : EuclideanSpace ℝ (Fin 2),
      q00 * u 0 ^ 2 + 2 * q01 * u 0 * u 1 + q11 * u 1 ^ 2 - (-cΩ) =
        dotProduct (affineToProj (Ω + u)) (MΓ.mulVec (affineToProj (Ω + u))) := fun u ↦ by
    have htr : TΩ.mulVec (affineToProj u) = affineToProj (Ω + u) := by
      have : Ω + u - Ω = u := add_sub_cancel_left Ω u
      nth_rw 1 [← this]; exact translationProjMatrix'_mulVec Ω (Ω + u)
    have hquad : dotProduct (affineToProj u) (M'.mulVec (affineToProj u)) =
        dotProduct (affineToProj (Ω + u)) (MΓ.mulVec (affineToProj (Ω + u))) := by
      dsimp [M']
      calc dotProduct (affineToProj u) ((TΩᵀ * MΓ * TΩ).mulVec (affineToProj u))
          = dotProduct (affineToProj u) (TΩᵀ.mulVec ((MΓ * TΩ).mulVec (affineToProj u))) := by
              simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        _ = dotProduct (vecMul (affineToProj u) TΩᵀ) ((MΓ * TΩ).mulVec (affineToProj u)) := by
              rw [dotProduct_mulVec]
        _ = dotProduct (TΩ.mulVec (affineToProj u)) (MΓ.mulVec (TΩ.mulVec (affineToProj u))) := by
              rw [vecMul_transpose, ← mulVec_mulVec]
        _ = dotProduct (affineToProj (Ω + u)) (MΓ.mulVec (affineToProj (Ω + u))) := by
              rw [htr]
    rw [← hquad]
    simp [mulVec, dotProduct, Fin.sum_univ_three, affineToProj_def, h02, h12, h20, h21, h22,
      h10]; ring
  let T := baryBasisMatrix h
  have hT : T.det ≠ 0 := baryBasisMatrix_det_ne_zero h
  have hTinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT)
  have hTTinv : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hT)
  have hMΓ_bary : ∀ x y z : ℝ, x + y + z = 1 →
      dotProduct (affineToProj (baryPoint A B C x y z))
        (MΓ.mulVec (affineToProj (baryPoint A B C x y z))) =
        dotProduct ![x, y, z] ((centralReflectionCircumconicBaryMatrix p q r).mulVec ![x, y, z]) :=
    fun x y z h1 ↦ by
    have hbp : affineToProj (baryPoint A B C x y z) = T.mulVec ![x, y, z] := by
      rw [← baryToProj_def, baryToProj_eq_smul_affineToProj h (by rw [h1]; exact one_ne_zero),
        h1, one_smul]
    rw [hbp]
    dsimp [MΓ, centralReflectionCircumconicProjMatrix]
    calc dotProduct (T.mulVec ![x, y, z])
          ((T⁻¹ᵀ * centralReflectionCircumconicBaryMatrix p q r * T⁻¹).mulVec
            (T.mulVec ![x, y, z]))
        = dotProduct (T.mulVec ![x, y, z])
            (T⁻¹ᵀ.mulVec ((centralReflectionCircumconicBaryMatrix p q r * T⁻¹).mulVec
              (T.mulVec ![x, y, z]))) := by
            simp only [Matrix.mul_assoc, ← mulVec_mulVec]
      _ = dotProduct (vecMul (T.mulVec ![x, y, z]) T⁻¹ᵀ)
            ((centralReflectionCircumconicBaryMatrix p q r * T⁻¹).mulVec
              (T.mulVec ![x, y, z])) := by
            rw [dotProduct_mulVec]
      _ = dotProduct (T⁻¹.mulVec (T.mulVec ![x, y, z]))
            ((centralReflectionCircumconicBaryMatrix p q r).mulVec
              (T⁻¹.mulVec (T.mulVec ![x, y, z]))) := by
            rw [vecMul_transpose, ← mulVec_mulVec]
      _ = dotProduct ![x, y, z]
            ((centralReflectionCircumconicBaryMatrix p q r).mulVec ![x, y, z]) := by
            rw [mulVec_mulVec, hTinv, one_mulVec]
  set s := p * q + q * r + r * p
  have h2s : 2 * s ≠ 0 := mul_ne_zero two_ne_zero hsteiner
  have hΩ_norm : Ω = baryPoint A B C (p * (q + r) / (2 * s)) (q * (r + p) / (2 * s))
      (r * (p + q) / (2 * s)) := by
    dsimp [Ω]
    rw [← baryPoint_smul A B C (inv_ne_zero h2s) (p * (q + r)) (q * (r + p)) (r * (p + q))]
    congr 1 <;> ring
  have hΩ_sum : p * (q + r) / (2 * s) + q * (r + p) / (2 * s) + r * (p + q) / (2 * s) = 1 := by
    have hsum2s : p * (q + r) + q * (r + p) + r * (p + q) = 2 * s := by dsimp [s]; ring
    field_simp [h2s]; linarith only [hsum2s]
  have hcΩ_val : -cΩ = (1 / 4 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) := by
    have h0 := hQ_eval 0
    simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, zero_sub, neg_neg] at h0
    rw [h0, hΩ_norm, hMΓ_bary _ _ _ hΩ_sum, centralReflection_bary_center_val hsteiner]
    ring
  have hc_pos : 0 < -cΩ := by
    rw [hcΩ_val]
    have hprod : p * q * r * (q + r) * (r + p) * (p + q) =
        (p * (q + r)) * (q * (r + p)) * (r * (p + q)) := by ring
    have hpos : 0 < p * q * r * (q + r) * (r + p) * (p + q) := by
      rw [hprod]; exact mul_pos (mul_pos hp_qr_pos hq_rp_pos) hr_pq_pos
    linarith only [hpos]
  set c := -cΩ
  have hQ_pos : ∀ u : EuclideanSpace ℝ (Fin 2), u ≠ 0 →
      0 < q00 * u 0 ^ 2 + 2 * q01 * u 0 * u 1 + q11 * u 1 ^ 2 := by
    intro u hu
    let w := T⁻¹.mulVec (affineToProj (Ω + u))
    have hTw : T.mulVec w = affineToProj (Ω + u) := by
      dsimp [w]; rw [mulVec_mulVec, hTTinv, one_mulVec]
    have hwsum : w 0 + w 1 + w 2 = 1 := by
      have h2 := congrFun hTw 2
      simpa [T, baryBasisMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] using h2
    have hpt_u : Ω + u = baryPoint A B C (w 0) (w 1) (w 2) := by
      apply affineToProj_injective
      have hw_vec : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
      have hb := baryToProj_eq_smul_affineToProj h (by rw [hwsum]; exact one_ne_zero)
      rw [hwsum, one_smul, baryToProj_def, ← hw_vec] at hb
      exact hTw.symm.trans hb
    let dx := w 0 - p * (q + r) / (2 * s)
    let dy := w 1 - q * (r + p) / (2 * s)
    have hdz : w 2 - r * (p + q) / (2 * s) = -(dx + dy) := by
      dsimp [dx, dy]; linarith only [hwsum, hΩ_sum]
    have hdxy : ¬ (dx = 0 ∧ dy = 0) := by
      rintro ⟨hdx0, hdy0⟩
      apply hu
      have hw0 : w 0 = p * (q + r) / (2 * s) := sub_eq_zero.mp hdx0
      have hw1 : w 1 = q * (r + p) / (2 * s) := sub_eq_zero.mp hdy0
      have hw2 : w 2 = r * (p + q) / (2 * s) := by linarith only [hwsum, hΩ_sum, hw0, hw1]
      have hΩu : Ω + u = Ω := by rw [hpt_u, hw0, hw1, hw2, ← hΩ_norm]
      have h0 : Ω + u = Ω + 0 := by rwa [add_zero]
      exact add_left_cancel h0
    have h1 := hQ_eval u
    rw [hpt_u, hMΓ_bary (w 0) (w 1) (w 2) hwsum] at h1
    have hw0 : w 0 = p * (q + r) / (2 * s) + dx := by dsimp [dx]; ring
    have hw1 : w 1 = q * (r + p) / (2 * s) + dy := by dsimp [dy]; ring
    have hw2 : w 2 = r * (p + q) / (2 * s) + -(dx + dy) := by linarith only [hdz]
    have hpos := centralReflection_bary_shift_and_pos (dx := dx) (dy := dy)
      hpq_pos hqr_pos hrp_pos hpqr hdxy
    dsimp only at hpos
    rw [← hw0, ← hw1, ← hw2] at hpos
    have hneg_c : -(1 / 4 : ℝ) * p * q * r * (q + r) * (r + p) * (p + q) = -c := by
      rw [hcΩ_val]; ring
    rw [hneg_c, ← h1] at hpos
    linarith only [hpos]
  have hq00_pos : 0 < q00 := by
    have h1 := hQ_pos !₂[1, 0] (fun h0 ↦
      one_ne_zero (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0))
    simpa using h1
  have hq11_pos : 0 < q11 := by
    have h1 := hQ_pos !₂[0, 1] (fun h0 ↦
      one_ne_zero (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0))
    simpa using h1
  have hdetQ_pos : 0 < q00 * q11 - q01 ^ 2 := by
    have h1 := hQ_pos !₂[q11, -q01] (fun h0 ↦
      hq11_pos.ne' (congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have heq : q00 * q11 ^ 2 + 2 * q01 * q11 * -q01 + q11 * (-q01) ^ 2 =
        q11 * (q00 * q11 - q01 ^ 2) := by ring
    rw [heq] at h1
    exact (mul_pos_iff_of_pos_left hq11_pos).mp h1
  let L := positive_definite_quad_cholesky hq00_pos hdetQ_pos hc_pos
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (AffineEquiv.vaddConst ℝ (-Ω)).trans L.toAffineEquiv
  have he_apply : ∀ X, e X = L (X - Ω) := fun X ↦ by
    dsimp [e]
    rw [sub_eq_add_neg]
  have hL_norm_sq : ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖L u‖ ^ 2 = (q00 * u 0 ^ 2 + 2 * q01 * u 0 * u 1 + q11 * u 1 ^ 2) / c :=
    positive_definite_quad_cholesky_norm_sq hq00_pos hdetQ_pos hc_pos
  have he : AffineIndependent ℝ ![e A, e B, e C] := by
    have hcomp : ![e A, e B, e C] = e ∘ ![A, B, C] := by ext i; fin_cases i <;> rfl
    rw [hcomp]; exact e.affineIndependent_iff.mpr h
  have hunit : ∀ X : EuclideanSpace ℝ (Fin 2),
      IsOnConic MΓ (affineToProj X) → ‖e X‖ ^ 2 = 1 := fun X hX ↦ by
    rw [he_apply, hL_norm_sq]
    have hq := hQ_eval (X - Ω)
    have hΩX : Ω + (X - Ω) = X := add_sub_cancel Ω X
    rw [hΩX, isOnConic_iff.mp hX] at hq
    have hnum : q00 * (X - Ω) 0 ^ 2 + 2 * q01 * (X - Ω) 0 * (X - Ω) 1 +
        q11 * (X - Ω) 1 ^ 2 = c := by
      dsimp [c] at hq ⊢; linarith only [hq]
    rw [hnum, div_self hc_pos.ne']
  have heΩ0 : e Ω = 0 := by rw [he_apply, sub_self, map_zero]
  set A' := e A; set B' := e B; set C' := e C
  have hhex_map : ∀ u v w : ℝ, u + v + w ≠ 0 →
      e (baryPoint A B C u v w) = baryPoint A' B' C' u v w := fun u v w huvw ↦
    map_baryPoint e.toAffineMap A B C huvw
  have hs_ne : s ≠ 0 := hsteiner
  have hHA1_u : ‖baryPoint A' B' C' 0 (q * (r + p)) (r * p)‖ ^ 2 = 1 := by
    have hsum : 0 + q * (r + p) + r * p = s := by dsimp [s]; ring
    rw [← hhex_map 0 (q * (r + p)) (r * p) (hsum ▸ hs_ne)]
    exact hunit _ hH1
  have hHA2_u : ‖baryPoint A' B' C' 0 (p * q) (r * (p + q))‖ ^ 2 = 1 := by
    have hsum : 0 + p * q + r * (p + q) = s := by dsimp [s]; ring
    rw [← hhex_map 0 (p * q) (r * (p + q)) (hsum ▸ hs_ne)]
    exact hunit _ hH2
  have hHB1_u : ‖baryPoint A' B' C' (p * (q + r)) 0 (q * r)‖ ^ 2 = 1 := by
    have hsum : p * (q + r) + 0 + q * r = s := by dsimp [s]; ring
    rw [← hhex_map (p * (q + r)) 0 (q * r) (hsum ▸ hs_ne)]
    exact hunit _ hH3
  have hHB2_u : ‖baryPoint A' B' C' (p * q) 0 (r * (p + q))‖ ^ 2 = 1 := by
    have hsum : p * q + 0 + r * (p + q) = s := by dsimp [s]; ring
    rw [← hhex_map (p * q) 0 (r * (p + q)) (hsum ▸ hs_ne)]
    exact hunit _ hH4
  have hHC1_u : ‖baryPoint A' B' C' (p * (q + r)) (q * r) 0‖ ^ 2 = 1 := by
    have hsum : p * (q + r) + q * r + 0 = s := by dsimp [s]; ring
    rw [← hhex_map (p * (q + r)) (q * r) 0 (hsum ▸ hs_ne)]
    exact hunit _ hH5
  have hHC2_u : ‖baryPoint A' B' C' (r * p) (q * (r + p)) 0‖ ^ 2 = 1 := by
    have hsum : r * p + q * (r + p) + 0 = s := by dsimp [s]; ring
    rw [← hhex_map (r * p) (q * (r + p)) 0 (hsum ▸ hs_ne)]
    exact hunit _ hH6
  obtain ⟨hnr_tilde, heΩ_K0, heP_H0, mu, hmu_ne, hp_orth, hq_orth, hr_orth⟩ :=
    unit_circle_hexagon_orthic_weights he hpq_pos hqr_pos hrp_pos hpqr
      hHA1_u hHA2_u hHB1_u hHB2_u hHC1_u hHC2_u
  have heΩ_K : e Ω = symmedianPoint A' B' C' := by
    have hsum : p * (q + r) + q * (r + p) + r * (p + q) = 2 * s := by dsimp [s]; ring
    exact (hhex_map _ _ _ (hsum ▸ mul_ne_zero two_ne_zero hs_ne)).trans heΩ_K0
  have heP_H : e (baryPoint A B C p q r) = baryOrthocenter A' B' C' :=
    (hhex_map p q r hpqr).trans heP_H0
  let E := affineEquivProjMatrix e
  have hEdet : E.det ≠ 0 := affineEquivProjMatrix_det_ne_zero e
  have hE : ∀ X, E.mulVec (affineToProj X) = affineToProj (e X) := affineEquivProjMatrix_mulVec e
  have hET : E * T = baryBasisMatrix he := by
    ext i j; fin_cases j
    · have hc := congrFun (hE A) i
      fin_cases i <;>
        simpa [E, T, A', baryBasisMatrix_def, Matrix.mul_apply, mulVec, dotProduct,
          affineToProj_def, Fin.sum_univ_three] using hc
    · have hc := congrFun (hE B) i
      fin_cases i <;>
        simpa [E, T, B', baryBasisMatrix_def, Matrix.mul_apply, mulVec, dotProduct,
          affineToProj_def, Fin.sum_univ_three] using hc
    · have hc := congrFun (hE C) i
      fin_cases i <;>
        simpa [E, T, C', baryBasisMatrix_def, Matrix.mul_apply, mulVec, dotProduct,
          affineToProj_def, Fin.sum_univ_three] using hc
  let T' := baryBasisMatrix he
  have hEinv : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hEdet)
  have hTinvEinv : T⁻¹ * E⁻¹ = T'⁻¹ := by
    have hmul : (T⁻¹ * E⁻¹) * T' = 1 := by
      calc (T⁻¹ * E⁻¹) * T' = (T⁻¹ * E⁻¹) * (E * T) := by dsimp [T']; rw [← hET]
        _ = T⁻¹ * (E⁻¹ * E) * T := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hEinv, Matrix.mul_one, hTinv]
    calc T⁻¹ * E⁻¹ = (T⁻¹ * E⁻¹) * (T' * T'⁻¹) := by
          rw [Matrix.mul_nonsing_inv T' (isUnit_iff_ne_zero.mpr (baryBasisMatrix_det_ne_zero he)),
            Matrix.mul_one]
      _ = ((T⁻¹ * E⁻¹) * T') * T'⁻¹ := by simp only [Matrix.mul_assoc]
      _ = T'⁻¹ := by rw [hmul, Matrix.one_mul]
  have hEinvtTinvt : E⁻¹ᵀ * T⁻¹ᵀ = T'⁻¹ᵀ := by
    rw [← Matrix.transpose_mul, hTinvEinv]
  have hbary_scale : inscribedConicBaryMatrix p q r =
      mu ^ 4 • inscribedConicBaryMatrix (innerFactorB A' B' C' * innerFactorC A' B' C')
        (innerFactorC A' B' C' * innerFactorA A' B' C')
        (innerFactorA A' B' C' * innerFactorB A' B' C') := by
    rw [hp_orth, hq_orth, hr_orth]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [inscribedConicBaryMatrix_def] <;> ring
  refine ⟨e, he, hnr_tilde, heΩ_K, heP_H, E, mu ^ 4, hEdet, pow_ne_zero 4 hmu_ne, hE, ?_⟩
  calc E⁻¹ᵀ * inscribedConicProjMatrix h p q r * E⁻¹
      = (E⁻¹ᵀ * T⁻¹ᵀ) * inscribedConicBaryMatrix p q r * (T⁻¹ * E⁻¹) := by
          rw [inscribedConicProjMatrix_def]; dsimp [T]; simp only [Matrix.mul_assoc]
    _ = T'⁻¹ᵀ * (mu ^ 4 • inscribedConicBaryMatrix
          (innerFactorB A' B' C' * innerFactorC A' B' C')
          (innerFactorC A' B' C' * innerFactorA A' B' C')
          (innerFactorA A' B' C' * innerFactorB A' B' C')) * T'⁻¹ := by
          rw [hEinvtTinvt, hTinvEinv, hbary_scale]
    _ = mu ^ 4 • orthicConicProjMatrix he := by
          rw [orthicConicProjMatrix_def, inscribedConicProjMatrix_def,
            Matrix.mul_smul, Matrix.smul_mul]

/-- **Theorem 3 (`\label{thm:perspector}`, inscribed-ellipse proof via `thm_anticomplement` and
Lemma 5, `main.tex:393-397`)**: For any inscribed ellipse (`0 < p * q`, `0 < q * r`,
`0 < r * p`, `p + q + r ≠ 0`), reducing to the orthic conic via
`exists_affineEquiv_inscribedEllipse_to_orthicConic`, applying `thm_anticomplement`, and pulling
back by affine invariance (`map_complement`, `map_isotomicConjugate`) proves that the center of
the inscribed ellipse is the complement of the isotomic conjugate of its perspector. -/
theorem thm_perspector_ellipse {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hpq_pos : 0 < p * q) (hqr_pos : 0 < q * r) (hrp_pos : 0 < r * p)
    (hpqr : p + q + r ≠ 0) :
    IsConicCenter (inscribedConicProjMatrix h p q r)
      (complement A B C (isotomicConjugate h (baryPoint A B C p q r))) := by
  have hp : p ≠ 0 := left_ne_zero_of_mul hpq_pos.ne'
  have hq : q ≠ 0 := right_ne_zero_of_mul hpq_pos.ne'
  have hr : r ≠ 0 := right_ne_zero_of_mul hqr_pos.ne'
  have hsteiner : p * q + q * r + r * p ≠ 0 := by linarith
  obtain ⟨e, he, hnr_tilde, heΩ_K, heP_H, E, c, hEdet, hc_ne, hE, hpush⟩ :=
    exists_affineEquiv_inscribedEllipse_to_orthicConic h hpq_pos hqr_pos hrp_pos hpqr
  set Ω := baryPoint A B C (p * (q + r)) (q * (r + p)) (r * (p + q))
  have hcenter_orth : IsConicCenter (c • orthicConicProjMatrix he) (e Ω) := by
    rw [heΩ_K, isConicCenter_iff]
    obtain ⟨c₀, hc₀, hvec⟩ :=
      isConicCenter_iff.mp (isConicCenter_orthicConicProjMatrix he hnr_tilde)
    refine ⟨c * c₀, mul_ne_zero hc_ne hc₀, ?_⟩
    rw [smul_mulVec, hvec, smul_smul]
  rw [← hpush, isConicCenter_map_affineEquiv hEdet e hE Ω] at hcenter_orth
  have hΩ_eq : Ω = complement A B C (isotomicConjugate h (baryPoint A B C p q r)) := by
    apply e.injective
    have hiso := map_isotomicConjugate e h he hpqr (by convert hsteiner using 1; ring)
    have hmapP : e (baryPoint A B C p q r) = baryPoint (e A) (e B) (e C) p q r :=
      map_baryPoint e.toAffineMap A B C hpqr
    rw [heΩ_K, thm_anticomplement he hnr_tilde, ← heP_H, hmapP, ← hiso]
    exact (map_complement e.toAffineMap A B C _).symm
  rwa [← hΩ_eq]

/-- **Theorem 3 (`\label{thm:perspector}`, full central inscribed conic statement,
`main.tex:175-178, 393-397`)**: For any central inscribed conic of $\triangle ABC$
($p, q, r \ne 0$, $p + q + r \ne 0$, $p q + q r + r p \ne 0$) with perspector
$P = \mathrm{bary}_{A,B,C}(p, q, r)$, the unique affine center of the conic is
`complement A B C (isotomicConjugate h P)`. -/
theorem thm_perspector {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpqr : p + q + r ≠ 0) (hsteiner : p * q + q * r + r * p ≠ 0) :
    IsConicCenter (inscribedConicProjMatrix h p q r)
      (complement A B C (isotomicConjugate h (baryPoint A B C p q r))) ∧
    ∀ Ω : EuclideanSpace ℝ (Fin 2),
      IsConicCenter (inscribedConicProjMatrix h p q r) Ω →
        Ω = complement A B C (isotomicConjugate h (baryPoint A B C p q r)) :=
  ⟨isConicCenter_inscribedConicProjMatrix h hp hq hr hpqr hsteiner, fun _ hΩ ↦
    isConicCenter_unique (inscribedConicProjMatrix_det_ne_zero h hp hq hr) hΩ
      (isConicCenter_inscribedConicProjMatrix h hp hq hr hpqr hsteiner)⟩

/-- **Corollary (`main.tex:399-403`)**: Among all central inscribed conics of $\triangle ABC$
($p, q, r \ne 0$, $p + q + r \ne 0$, $p q + q r + r p \ne 0$), there exists one and only one
inscribed conic whose perspector $P = \mathrm{bary}_{A,B,C}(p, q, r)$ coincides with its center:
namely the Steiner inellipse `steinerInconicProjMatrix h` centered at the centroid
$G = \mathrm{bary}_{A,B,C}(1, 1, 1)$. -/
theorem corollary_steiner_unique_fixed_perspector {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    IsConicCenter (steinerInconicProjMatrix h) (baryPoint A B C 1 1 1) ∧
    ∀ {p q r : ℝ}, p ≠ 0 → q ≠ 0 → r ≠ 0 →
      p + q + r ≠ 0 → p * q + q * r + r * p ≠ 0 →
      IsConicCenter (inscribedConicProjMatrix h p q r) (baryPoint A B C p q r) →
        baryPoint A B C p q r = baryPoint A B C 1 1 1 ∧
        inscribedConicProjMatrix h p q r = p ^ 4 • steinerInconicProjMatrix h := by
  refine ⟨isConicCenter_steinerInconicProjMatrix h,
    fun {p q r} hp hq hr hpqr hsteiner hPcenter ↦ ?_⟩
  have hΩ := (thm_perspector h hp hq hr hpqr hsteiner).2 (baryPoint A B C p q r) hPcenter
  have hsum : q * r + p * r + p * q ≠ 0 := by convert hsteiner using 1; ring
  rw [isotomicConjugate_baryPoint h hpqr, complement_baryPoint A B C hsum] at hΩ
  have hsum2 : (p * r + p * q) + (p * q + q * r) + (q * r + p * r) ≠ 0 := by
    have heq : (p * r + p * q) + (p * q + q * r) + (q * r + p * r) =
        2 * (p * q + q * r + r * p) := by ring
    rw [heq]; exact mul_ne_zero two_ne_zero hsteiner
  rcases (baryPoint_eq_baryPoint_iff h hpqr hsum2).mp hΩ with ⟨k, hk, hkx, hky, hkz⟩
  have hqr_k : k * (q + r) = 1 := by
    have : p * (k * (q + r) - 1) = 0 := by linear_combination -hkx
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hp)
  have hrp_k : k * (r + p) = 1 := by
    have : q * (k * (r + p) - 1) = 0 := by linear_combination -hky
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hq)
  have hpq_k : k * (p + q) = 1 := by
    have : r * (k * (p + q) - 1) = 0 := by linear_combination -hkz
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hr)
  have hpq_eq : p = q := by
    have : k * (q - p) = 0 := by linear_combination hqr_k - hrp_k
    exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hk)).symm
  have hpr_eq : p = r := by
    have : k * (r - q) = 0 := by linear_combination hrp_k - hpq_k
    exact hpq_eq.trans (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hk)).symm
  have hbary_ppp : inscribedConicBaryMatrix p p p =
      p ^ 4 • inscribedConicBaryMatrix 1 1 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [inscribedConicBaryMatrix_def] <;> ring
  refine ⟨?_, ?_⟩
  · rw [← hpq_eq, ← hpr_eq, ← baryPoint_smul A B C hp 1 1 1]; congr 1 <;> ring
  · rw [← hpq_eq, ← hpr_eq, steinerInconicProjMatrix_def, inscribedConicProjMatrix_def,
      inscribedConicProjMatrix_def, hbary_ppp, Matrix.mul_smul, Matrix.smul_mul]

end CentralReflectionAndPerspector

section NonVacuityWitnesses

/-- Concrete first vertex $(0, 0)$ of the acute non-right witness triangle. -/
def witnessA : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]

/-- Concrete second vertex $(4, 0)$ of the acute non-right witness triangle. -/
def witnessB : EuclideanSpace ℝ (Fin 2) := !₂[4, 0]

/-- Concrete third vertex $(1, 3)$ of the acute non-right witness triangle. -/
def witnessC : EuclideanSpace ℝ (Fin 2) := !₂[1, 3]

/-- Affine independence of the acute witness triangle `(witnessA, witnessB, witnessC)`. -/
theorem witness_affineIndependent :
    AffineIndependent ℝ ![witnessA, witnessB, witnessC] := by
  rw [affineIndependent_fin_three_iff_linearIndependent_vsub, Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) hg
  have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, vsub_eq_sub, PiLp.sub_apply,
    smul_eq_mul, witnessA, witnessB, witnessC] at h0 h1
  intro i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; linarith
  · simp only [Fin.mk_one, Fin.isValue]; linarith

private theorem witness_isNonRightTriangle :
    IsNonRightTriangle witnessA witnessB witnessC := by
  rw [isNonRightTriangle_iff, innerFactorA_apply, innerFactorB_apply, innerFactorC_apply,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, vsub_eq_sub, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    witnessA, witnessB, witnessC]
  norm_num

/-- Non-vacuity witness instantiating `thm_ortic`, `thm_anticomplement`, `lemma_ortic_hexagon`,
`thm_perspector_ellipse`, and `corollary_steiner_unique_fixed_perspector` on the acute planar
triangle $(0, 0), (4, 0), (1, 3)$ and non-centroid perspector weights $(1, 2, 3)$. -/
theorem nonvacuity_witness_acute_triangle :
    IsConicCenter (orthicConicProjMatrix witness_affineIndependent)
      (symmedianPoint witnessA witnessB witnessC) ∧
    symmedianPoint witnessA witnessB witnessC =
      complement witnessA witnessB witnessC
        (isotomicConjugate witness_affineIndependent
          (baryOrthocenter witnessA witnessB witnessC)) ∧
    IsConicCenter (inscribedConicProjMatrix witness_affineIndependent 1 2 3)
      (complement witnessA witnessB witnessC
        (isotomicConjugate witness_affineIndependent
          (baryPoint witnessA witnessB witnessC 1 2 3))) ∧
    baryPoint witnessA witnessB witnessC 1 2 3 ≠
      baryPoint witnessA witnessB witnessC 1 1 1 := by
  refine ⟨(thm_ortic witness_affineIndependent witness_isNonRightTriangle).1,
    thm_anticomplement witness_affineIndependent witness_isNonRightTriangle,
    thm_perspector_ellipse witness_affineIndependent (p := 1) (q := 2) (r := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num), ?_⟩
  intro heq
  rcases (baryPoint_eq_baryPoint_iff witness_affineIndependent (by norm_num)
    (by norm_num)).mp heq with ⟨k, _, hkx, hky, _⟩
  linarith

end NonVacuityWitnesses

end Papers.arxiv_2201_05631
