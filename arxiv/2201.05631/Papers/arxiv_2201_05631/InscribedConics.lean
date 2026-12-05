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

/-!
# Inscribed Conics, Perspectors, Orthic Conic, and Steiner Inellipse

Three-parameter barycentric-projective family of conics inscribed in a triangle, construction of
the perspector from sideline tangency points, nonexistence of affine centers for inscribed
parabolas, and the orthic conic and Steiner inellipse specializations for *Fine proprieties of
Lemoine point and the inscribed conic* (`arXiv:2201.05631`).

## Main declarations
* `inscribedConicBaryMatrix`, `inscribedConicProjMatrix`,
  `inscribedConicProjMatrix_tangent_sides`, `existsUnique_inscribedConicProjMatrix_up_to_scale`,
  `isConicCenter_inscribedConicProjMatrix`: unique inscribed conic with perspector
  $\mathrm{bary}_{A,B,C}(p, q, r)$ and its center $\mathrm{complement}(\mathrm{isotomic}(P))$.
* `exists_perspector_of_tangent_sides`, `not_exists_isConicCenter_of_parabola`: Brianchon-style
  perspector construction from sideline tangency points (`\label{fig:isca}`) and sharpness showing
  inscribed parabolas ($p q + q r + r p = 0$) have no affine center.
* `orthicConicProjMatrix`, `orthicConicProjMatrix_tangent_sides`,
  `isConicCenter_orthicConicProjMatrix`: orthic conic touching sidelines at altitude feet and
  centered at the Lemoine point $K$.
* `steinerInconicProjMatrix`, `steinerInconicProjMatrix_tangent_sides`,
  `isConicCenter_steinerInconicProjMatrix`: Steiner inellipse touching sidelines at midpoints and
  centered at the centroid $G$.

## Source correspondence
* `main.tex` (`arXiv:2201.05631`), Sections 1, 3--4
  (`\ref{fig:isca}`, `\ref{thm:ortic}`, `\ref{thm:perspector}`, and the Steiner conic corollary).
-/

public section

open EuclideanGeometry Matrix
open scoped InnerProductSpace Affine Matrix

namespace Papers.arxiv_2201_05631

section InscribedConics

/-- Symmetric $3 \times 3$ barycentric matrix of the inscribed conic tangent to the sidelines of a
triangle at homogeneous barycentric points $(0, q, r)$, $(p, 0, r)$, and $(p, q, 0)$. -/
def inscribedConicBaryMatrix (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![q ^ 2 * r ^ 2, -(p * q * r ^ 2), -(p * q ^ 2 * r)],
      ![-(p * q * r ^ 2), p ^ 2 * r ^ 2, -(p ^ 2 * q * r)],
      ![-(p * q ^ 2 * r), -(p ^ 2 * q * r), p ^ 2 * q ^ 2]]

/-- Definitional unfolding of `inscribedConicBaryMatrix`. -/
theorem inscribedConicBaryMatrix_def (p q r : ℝ) :
    inscribedConicBaryMatrix p q r = Matrix.of
      ![![q ^ 2 * r ^ 2, -(p * q * r ^ 2), -(p * q ^ 2 * r)],
        ![-(p * q * r ^ 2), p ^ 2 * r ^ 2, -(p ^ 2 * q * r)],
        ![-(p * q ^ 2 * r), -(p ^ 2 * q * r), p ^ 2 * q ^ 2]] := by rfl

/-- `inscribedConicBaryMatrix p q r` is symmetric. -/
theorem inscribedConicBaryMatrix_isSymm (p q r : ℝ) : (inscribedConicBaryMatrix p q r).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Closed-form determinant `-4 * p ^ 4 * q ^ 4 * r ^ 4` of `inscribedConicBaryMatrix p q r`. -/
theorem inscribedConicBaryMatrix_det (p q r : ℝ) :
    (inscribedConicBaryMatrix p q r).det = -4 * p ^ 4 * q ^ 4 * r ^ 4 := by
  rw [inscribedConicBaryMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Projective $3 \times 3$ matrix of the inscribed conic of $\triangle ABC$ with perspector
$\mathrm{bary}_{A,B,C}(p, q, r)$. -/
noncomputable def inscribedConicProjMatrix {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (p q r : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (baryBasisMatrix h)⁻¹ᵀ * inscribedConicBaryMatrix p q r * (baryBasisMatrix h)⁻¹

/-- Definitional unfolding of `inscribedConicProjMatrix`. -/
theorem inscribedConicProjMatrix_def {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (p q r : ℝ) :
    inscribedConicProjMatrix h p q r =
      (baryBasisMatrix h)⁻¹ᵀ * inscribedConicBaryMatrix p q r * (baryBasisMatrix h)⁻¹ := by rfl

/-- `inscribedConicProjMatrix h p q r` is symmetric. -/
theorem inscribedConicProjMatrix_isSymm {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (p q r : ℝ) :
    (inscribedConicProjMatrix h p q r).IsSymm := by
  rw [inscribedConicProjMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    transpose_transpose, (inscribedConicBaryMatrix_isSymm p q r).eq]
  simp only [Matrix.mul_assoc]

/-- `inscribedConicProjMatrix h p q r` is nonsingular whenever $p, q, r \ne 0$. -/
theorem inscribedConicProjMatrix_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    (inscribedConicProjMatrix h p q r).det ≠ 0 := by
  have hTinv : (baryBasisMatrix h)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (baryBasisMatrix_det_ne_zero h)
  rw [inscribedConicProjMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    inscribedConicBaryMatrix_det]
  exact mul_ne_zero (mul_ne_zero hTinv (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 4 hp)) (pow_ne_zero 4 hq)) (pow_ne_zero 4 hr))) hTinv

private lemma inscribedConicBaryMatrix_mulVec_bases (p q r : ℝ) :
    (inscribedConicBaryMatrix p q r).mulVec ![0, q, r] = (-2 * p * q ^ 2 * r ^ 2) • ![1, 0, 0] ∧
    (inscribedConicBaryMatrix p q r).mulVec ![p, 0, r] = (-2 * p ^ 2 * q * r ^ 2) • ![0, 1, 0] ∧
    (inscribedConicBaryMatrix p q r).mulVec ![p, q, 0] = (-2 * p ^ 2 * q ^ 2 * r) • ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i; fin_cases i <;>
      simp [inscribedConicBaryMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Figure `\ref{fig:isca}` (`main.tex:106`): `inscribedConicProjMatrix h p q r` is tangent to
all three sidelines `baryLineToProj h 1 0 0`, `0 1 0`, `0 0 1` at the cevian feet
`baryPoint A B C 0 q r`, `baryPoint A B C p 0 r`, `baryPoint A B C p q 0` of $(p, q, r)$. -/
theorem inscribedConicProjMatrix_tangent_sides {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q + r ≠ 0) (hrp : r + p ≠ 0) (hpq : p + q ≠ 0) :
    IsTangentToConic (inscribedConicProjMatrix h p q r) (baryLineToProj h 1 0 0) ∧
    IsTangentToConic (inscribedConicProjMatrix h p q r) (baryLineToProj h 0 1 0) ∧
    IsTangentToConic (inscribedConicProjMatrix h p q r) (baryLineToProj h 0 0 1) ∧
    IsOnConic (inscribedConicProjMatrix h p q r) (affineToProj (baryPoint A B C 0 q r)) ∧
    IsOnConic (inscribedConicProjMatrix h p q r) (affineToProj (baryPoint A B C p 0 r)) ∧
    IsOnConic (inscribedConicProjMatrix h p q r) (affineToProj (baryPoint A B C p q 0)) ∧
    (inscribedConicProjMatrix h p q r).mulVec (baryToProj h 0 q r) =
      (-2 * p * q ^ 2 * r ^ 2) • baryLineToProj h 1 0 0 ∧
    (inscribedConicProjMatrix h p q r).mulVec (baryToProj h p 0 r) =
      (-2 * p ^ 2 * q * r ^ 2) • baryLineToProj h 0 1 0 ∧
    (inscribedConicProjMatrix h p q r).mulVec (baryToProj h p q 0) =
      (-2 * p ^ 2 * q ^ 2 * r) • baryLineToProj h 0 0 1 := by
  let T := baryBasisMatrix h
  have hT : T.det ≠ 0 := baryBasisMatrix_det_ne_zero h
  have hTinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hT)
  have hTinv_det : T⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hT
  have hconj : ∀ v : Fin 3 → ℝ,
      (inscribedConicProjMatrix h p q r).mulVec (T.mulVec v) =
        T⁻¹ᵀ.mulVec ((inscribedConicBaryMatrix p q r).mulVec v) := fun v ↦ by
    change (T⁻¹ᵀ * inscribedConicBaryMatrix p q r * T⁻¹).mulVec (T.mulVec v) =
      T⁻¹ᵀ.mulVec ((inscribedConicBaryMatrix p q r).mulVec v)
    simp only [mulVec_mulVec, Matrix.mul_assoc, hTinv, Matrix.mul_one]
  obtain ⟨hb1, hb2, hb3⟩ := inscribedConicBaryMatrix_mulVec_bases p q r
  have hm1 : (inscribedConicProjMatrix h p q r).mulVec (baryToProj h 0 q r) =
      (-2 * p * q ^ 2 * r ^ 2) • baryLineToProj h 1 0 0 := by
    rw [baryToProj_def, baryLineToProj_def, hconj, hb1, mulVec_smul]
  have hm2 : (inscribedConicProjMatrix h p q r).mulVec (baryToProj h p 0 r) =
      (-2 * p ^ 2 * q * r ^ 2) • baryLineToProj h 0 1 0 := by
    rw [baryToProj_def, baryLineToProj_def, hconj, hb2, mulVec_smul]
  have hm3 : (inscribedConicProjMatrix h p q r).mulVec (baryToProj h p q 0) =
      (-2 * p ^ 2 * q ^ 2 * r) • baryLineToProj h 0 0 1 := by
    rw [baryToProj_def, baryLineToProj_def, hconj, hb3, mulVec_smul]
  have hon_bary : ∀ x y z : ℝ,
      IsOnConic (inscribedConicProjMatrix h p q r) (baryToProj h x y z) ↔
        IsOnConic (inscribedConicBaryMatrix p q r) ![x, y, z] := fun x y z ↦ by
    rw [baryToProj_def, isOnConic_mulVec, inscribedConicProjMatrix_def]
    have hTt : Tᵀ * T⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hTinv, Matrix.transpose_one]
    have hmat : Tᵀ * (T⁻¹ᵀ * inscribedConicBaryMatrix p q r * T⁻¹) * T =
        inscribedConicBaryMatrix p q r := by
      simp only [Matrix.mul_assoc]; rw [hTinv, Matrix.mul_one, ← Matrix.mul_assoc, hTt,
        Matrix.one_mul]
    rw [hmat]
  have htan_bary : ∀ x y z : ℝ,
      IsTangentToConic (inscribedConicProjMatrix h p q r) (baryLineToProj h x y z) ↔
        IsTangentToConic (inscribedConicBaryMatrix p q r) ![x, y, z] := fun x y z ↦ by
    rw [baryLineToProj_def, inscribedConicProjMatrix_def,
      isTangentToConic_mulVec_transpose hTinv_det]
  have hadj_tan : ∀ (v l : Fin 3 → ℝ) (k : ℝ), k ≠ 0 →
      (inscribedConicBaryMatrix p q r).mulVec v = k • l →
      dotProduct v l = 0 → IsTangentToConic (inscribedConicBaryMatrix p q r) l := by
    intro v l k hk hvl hdot
    have hadj : (inscribedConicBaryMatrix p q r).adjugate.mulVec l =
        ((inscribedConicBaryMatrix p q r).det * k⁻¹) • v := by
      have h1 := congrArg (inscribedConicBaryMatrix p q r).adjugate.mulVec hvl
      rw [mulVec_mulVec, Matrix.adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at h1
      have h2 := congrArg (fun u : Fin 3 → ℝ ↦ k⁻¹ • u) h1
      simp only [smul_smul, inv_mul_cancel₀ hk, one_smul, mul_comm k⁻¹] at h2; exact h2.symm
    rw [isTangentToConic_iff, hadj, dotProduct_smul, smul_eq_mul, dotProduct_comm, hdot, mul_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm1, hm2, hm3⟩
  · exact (htan_bary 1 0 0).mpr <| hadj_tan ![0, q, r] ![1, 0, 0] (-2 * p * q ^ 2 * r ^ 2)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hp) (pow_ne_zero 2 hq))
        (pow_ne_zero 2 hr)) hb1 (by simp [dotProduct, Fin.sum_univ_three])
  · exact (htan_bary 0 1 0).mpr <| hadj_tan ![p, 0, r] ![0, 1, 0] (-2 * p ^ 2 * q * r ^ 2)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp)) hq)
        (pow_ne_zero 2 hr)) hb2 (by simp [dotProduct, Fin.sum_univ_three])
  · exact (htan_bary 0 0 1).mpr <| hadj_tan ![p, q, 0] ![0, 0, 1] (-2 * p ^ 2 * q ^ 2 * r)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp))
        (pow_ne_zero 2 hq)) hr) hb3 (by simp [dotProduct, Fin.sum_univ_three])
  · have hsum : (0 : ℝ) + q + r ≠ 0 := by intro h0; exact hqr (by linarith)
    rw [← isOnConic_smul_iff hsum, ← baryToProj_eq_smul_affineToProj h hsum, hon_bary,
      isOnConic_iff, hb1, dotProduct_smul, smul_eq_mul]; simp [dotProduct, Fin.sum_univ_three]
  · have hsum : p + 0 + r ≠ 0 := by intro h0; exact hrp (by linarith)
    rw [← isOnConic_smul_iff hsum, ← baryToProj_eq_smul_affineToProj h hsum, hon_bary,
      isOnConic_iff, hb2, dotProduct_smul, smul_eq_mul]; simp [dotProduct, Fin.sum_univ_three]
  · have hsum : p + q + 0 ≠ 0 := by intro h0; exact hpq (by linarith)
    rw [← isOnConic_smul_iff hsum, ← baryToProj_eq_smul_affineToProj h hsum, hon_bary,
      isOnConic_iff, hb3, dotProduct_smul, smul_eq_mul]; simp [dotProduct, Fin.sum_univ_three]

private lemma baryMatrix_isSymm {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm) :
    ∀ i j : Fin 3,
      ((baryBasisMatrix h)ᵀ * M * baryBasisMatrix h) j i =
        ((baryBasisMatrix h)ᵀ * M * baryBasisMatrix h) i j := fun i j ↦ by
  have hsym : ((baryBasisMatrix h)ᵀ * M * baryBasisMatrix h).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hMsym.eq]
    simp only [Matrix.mul_assoc]
  exact congrFun (congrFun hsym i) j

private lemma baryMatrix_polar_eq {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {M : Matrix (Fin 3) (Fin 3) ℝ}
    {u v w x y z : ℝ} (huvw : u + v + w ≠ 0) (hxyz : x + y + z ≠ 0)
    (htan : dotProduct (M.mulVec (affineToProj (baryPoint A B C u v w)))
      (affineToProj (baryPoint A B C x y z)) = 0) :
    dotProduct (((baryBasisMatrix h)ᵀ * M * baryBasisMatrix h).mulVec ![u, v, w])
      ![x, y, z] = 0 := by
  have h1 := congrArg (fun t : ℝ ↦ (u + v + w) * ((x + y + z) * t)) htan
  rw [mul_zero, ← smul_eq_mul (u + v + w), ← smul_eq_mul (x + y + z), ← dotProduct_smul,
    ← smul_dotProduct, ← mulVec_smul, ← baryToProj_eq_smul_affineToProj h huvw,
    ← baryToProj_eq_smul_affineToProj h hxyz, baryToProj_def, baryToProj_def] at h1
  simp only [mul_zero] at h1
  rwa [← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]

/-- Figure `\ref{fig:isca}` (`main.tex:106`): uniqueness up to a nonzero scalar multiple of the
inscribed conic touching the sidelines $BC, CA, AB$ at the cevian feet of $(p, q, r)$. -/
theorem existsUnique_inscribedConicProjMatrix_up_to_scale {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hq : q ≠ 0) (hr : r ≠ 0)
    (hqr : q + r ≠ 0) (hrp : r + p ≠ 0) (hpq : p + q ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hMsym : M.IsSymm)
    (htanBC_B : dotProduct (M.mulVec (affineToProj (baryPoint A B C 0 q r))) (affineToProj B) = 0)
    (htanBC_C : dotProduct (M.mulVec (affineToProj (baryPoint A B C 0 q r))) (affineToProj C) = 0)
    (htanCA_C : dotProduct (M.mulVec (affineToProj (baryPoint A B C p 0 r))) (affineToProj C) = 0)
    (htanCA_A : dotProduct (M.mulVec (affineToProj (baryPoint A B C p 0 r))) (affineToProj A) = 0)
    (htanAB_A : dotProduct (M.mulVec (affineToProj (baryPoint A B C p q 0))) (affineToProj A) = 0)
    (htanAB_B : dotProduct (M.mulVec (affineToProj (baryPoint A B C p q 0))) (affineToProj B) = 0) :
    ∃! c : ℝ, M = c • inscribedConicProjMatrix h p q r := by
  let T := baryBasisMatrix h
  let N := Tᵀ * M * T
  have hNsym : ∀ i j, N j i = N i j := baryMatrix_isSymm h hMsym
  have hsumA : (0 : ℝ) + q + r ≠ 0 := by rwa [zero_add]
  have hsumB : p + 0 + r ≠ 0 := by rwa [add_zero, add_comm]
  have hsumC : p + q + 0 ≠ 0 := by rwa [add_zero]
  have e1 : N 1 1 * q + N 1 2 * r = 0 := by
    have h1 : dotProduct (N.mulVec ![0, q, r]) ![0, 1, 0] = 0 :=
      baryMatrix_polar_eq h hsumA (by norm_num) (by rwa [baryPoint_zero_one_zero])
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h1
  have e2 : N 1 2 * q + N 2 2 * r = 0 := by
    have h1 : dotProduct (N.mulVec ![0, q, r]) ![0, 0, 1] = 0 :=
      baryMatrix_polar_eq h hsumA (by norm_num) (by rwa [baryPoint_zero_zero_one])
    simpa [mulVec, dotProduct, Fin.sum_univ_three, hNsym 1 2] using h1
  have e3 : N 0 0 * p + N 0 2 * r = 0 := by
    have h1 : dotProduct (N.mulVec ![p, 0, r]) ![1, 0, 0] = 0 :=
      baryMatrix_polar_eq h hsumB (by norm_num) (by rwa [baryPoint_one_zero_zero])
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h1
  have e4 : N 0 2 * p + N 2 2 * r = 0 := by
    have h1 : dotProduct (N.mulVec ![p, 0, r]) ![0, 0, 1] = 0 :=
      baryMatrix_polar_eq h hsumB (by norm_num) (by rwa [baryPoint_zero_zero_one])
    simpa [mulVec, dotProduct, Fin.sum_univ_three, hNsym 0 2] using h1
  have e5 : N 0 0 * p + N 0 1 * q = 0 := by
    have h1 : dotProduct (N.mulVec ![p, q, 0]) ![1, 0, 0] = 0 :=
      baryMatrix_polar_eq h hsumC (by norm_num) (by rwa [baryPoint_one_zero_zero])
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h1
  have e6 : N 0 1 * p + N 1 1 * q = 0 := by
    have h1 : dotProduct (N.mulVec ![p, q, 0]) ![0, 1, 0] = 0 :=
      baryMatrix_polar_eq h hsumC (by norm_num) (by rwa [baryPoint_zero_one_zero])
    simpa [mulVec, dotProduct, Fin.sum_univ_three, hNsym 0 1] using h1
  let c := N 0 0 / (q ^ 2 * r ^ 2)
  have hN00 : N 0 0 = c * (q ^ 2 * r ^ 2) := by dsimp [c]; field_simp [hq, hr]
  have hN01 : N 0 1 = c * -(p * q * r ^ 2) := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination e5 - p * hN00 : q * (N 0 1 - c * -(p * q * r ^ 2)) = 0)).resolve_left hq
  have hN02 : N 0 2 = c * -(p * q ^ 2 * r) := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination e3 - p * hN00 : r * (N 0 2 - c * -(p * q ^ 2 * r)) = 0)).resolve_left hr
  have hN11 : N 1 1 = c * (p ^ 2 * r ^ 2) := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination e6 - p * hN01 : q * (N 1 1 - c * (p ^ 2 * r ^ 2)) = 0)).resolve_left hq
  have hN12 : N 1 2 = c * -(p ^ 2 * q * r) := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination e1 - q * hN11 : r * (N 1 2 - c * -(p ^ 2 * q * r)) = 0)).resolve_left hr
  have hN22 : N 2 2 = c * (p ^ 2 * q ^ 2) := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination e4 - p * hN02 : r * (N 2 2 - c * (p ^ 2 * q ^ 2)) = 0)).resolve_left hr
  have hN_eq : N = c • inscribedConicBaryMatrix p q r := by
    ext i j; fin_cases i <;> fin_cases j
    · simp [inscribedConicBaryMatrix_def, hN00]
    · simp [inscribedConicBaryMatrix_def, hN01]
    · simp [inscribedConicBaryMatrix_def, hN02]
    · exact (hNsym 1 0).symm.trans (hN01.trans (by simp [inscribedConicBaryMatrix_def]))
    · simp [inscribedConicBaryMatrix_def, hN11]
    · simp [inscribedConicBaryMatrix_def, hN12]
    · exact (hNsym 2 0).symm.trans (hN02.trans (by simp [inscribedConicBaryMatrix_def]))
    · exact (hNsym 2 1).symm.trans (hN12.trans (by simp [inscribedConicBaryMatrix_def]))
    · simp [inscribedConicBaryMatrix_def, hN22]
  have hTdet : T.det ≠ 0 := baryBasisMatrix_det_ne_zero h
  have hTinv : T⁻¹ * T = 1 := Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hTdet)
  have hTtinv : T⁻¹ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul,
      Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hTdet), Matrix.transpose_one]
  refine ⟨c, ?_, fun c' hc' ↦ ?_⟩
  · calc M = (T⁻¹ᵀ * Tᵀ) * M * (T * T⁻¹) := by
          rw [hTtinv, Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hTdet),
            Matrix.one_mul, Matrix.mul_one]
      _ = T⁻¹ᵀ * N * T⁻¹ := by simp only [N, Matrix.mul_assoc]
      _ = c • inscribedConicProjMatrix h p q r := by
          rw [hN_eq, inscribedConicProjMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
  · have hN' : N = c' • inscribedConicBaryMatrix p q r := by
      have hTt : Tᵀ * T⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hTinv, Matrix.transpose_one]
      calc N = Tᵀ * (c' • inscribedConicProjMatrix h p q r) * T := by rw [← hc']
        _ = c' • ((Tᵀ * T⁻¹ᵀ) * inscribedConicBaryMatrix p q r * (T⁻¹ * T)) := by
            rw [inscribedConicProjMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
            simp only [Matrix.mul_assoc]; rfl
        _ = c' • inscribedConicBaryMatrix p q r := by
            rw [hTt, hTinv, Matrix.one_mul, Matrix.mul_one]
    have h00' : c' * (q ^ 2 * r ^ 2) = c * (q ^ 2 * r ^ 2) := by
      have := congrFun (congrFun (hN'.symm.trans hN_eq) 0) 0
      simpa [inscribedConicBaryMatrix_def] using this
    exact (mul_eq_mul_right_iff.mp h00').resolve_right
      (mul_ne_zero (pow_ne_zero 2 hq) (pow_ne_zero 2 hr))

private lemma mem_line_pair_ne_coords {X Y Z : EuclideanSpace ℝ (Fin 2)}
    (hmem : X ∈ line[ℝ, Y, Z]) (hXY : X ≠ Y) (hXZ : X ≠ Z) :
    ∃ t : ℝ, t ≠ 0 ∧ 1 - t ≠ 0 ∧ X = AffineMap.lineMap Y Z t := by
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem (left_mem_affineSpan_pair ℝ Y Z),
    direction_affineSpan, vectorSpan_pair_rev, Submodule.mem_span_singleton] at hmem
  rcases hmem with ⟨t, ht⟩
  have hX : X = AffineMap.lineMap Y Z t := by
    apply eq_of_vsub_eq_zero
    rw [AffineMap.lineMap_apply, vsub_vadd_eq_vsub_sub, ht, sub_self]
  refine ⟨t, fun ht0 ↦ hXY ?_, fun ht1 ↦ hXZ ?_, hX⟩
  · rw [hX, ht0, AffineMap.lineMap_apply_zero]
  · rw [hX, ← sub_eq_zero.mp ht1, AffineMap.lineMap_apply_one]

private lemma lineMap_eq_baryPoint_BC (A B C : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    AffineMap.lineMap B C t = baryPoint A B C 0 (1 - t) t := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ B, AffineMap.lineMap_apply, vadd_vsub,
    baryPoint_vsub_right A B C B (by ring_nf; exact one_ne_zero)]
  simp only [vsub_self, smul_zero, zero_add]; module

private lemma lineMap_eq_baryPoint_CA (A B C : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    AffineMap.lineMap C A t = baryPoint A B C t 0 (1 - t) := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ C, AffineMap.lineMap_apply, vadd_vsub,
    baryPoint_vsub_right A B C C (by ring_nf; exact one_ne_zero)]
  simp only [vsub_self, smul_zero, add_zero]; module

private lemma lineMap_eq_baryPoint_AB (A B C : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    AffineMap.lineMap A B t = baryPoint A B C (1 - t) t 0 := by
  apply eq_of_vsub_eq_zero
  rw [← vsub_sub_vsub_cancel_right _ _ A, AffineMap.lineMap_apply, vadd_vsub,
    baryPoint_vsub_right A B C A (by ring_nf; exact one_ne_zero)]
  simp only [vsub_self, smul_zero, zero_add, add_zero]; module

private lemma baryPoint_eq_from_ratio {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {u₁ v₁ w₁ u₂ v₂ w₂ k : ℝ}
    (hs₁ : u₁ + v₁ + w₁ ≠ 0) (hs₂ : u₂ + v₂ + w₂ ≠ 0) (hk : k ≠ 0)
    (hu : u₁ = k * u₂) (hv : v₁ = k * v₂) (hw : w₁ = k * w₂) :
    baryPoint A B C u₂ v₂ w₂ = baryPoint A B C u₁ v₁ w₁ :=
  ((baryPoint_eq_baryPoint_iff h hs₁ hs₂).mpr ⟨k, hk, hu, hv, hw⟩).symm

/-- Figure `\ref{fig:isca}` and Introduction (`main.tex:114-116`): for any nonsingular symmetric
conic touching the three sidelines of $\triangle ABC$ at interior/non-vertex points
$A' \in BC$, $B' \in CA$, $C' \in AB$, there exist nonzero weights $(p, q, r)$ and $c \ne 0$
with $A' = \mathrm{bary}_{A,B,C}(0, q, r)$, $B' = \mathrm{bary}_{A,B,C}(p, 0, r)$,
$C' = \mathrm{bary}_{A,B,C}(p, q, 0)$, $M = c \cdot \mathrm{inscribedConicProjMatrix}_h(p, q, r)$,
such that the cevians $AA', BB', CC'$ are projectively concurrent, and when $p + q + r \ne 0$
they concur at the affine perspector $\mathrm{bary}_{A,B,C}(p, q, r)$. -/
theorem exists_perspector_of_tangent_sides {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    {A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hA'mem : A' ∈ line[ℝ, B, C]) (hA'B : A' ≠ B) (hA'C : A' ≠ C)
    (hB'mem : B' ∈ line[ℝ, C, A]) (hB'C : B' ≠ C) (hB'A : B' ≠ A)
    (hC'mem : C' ∈ line[ℝ, A, B]) (hC'A : C' ≠ A) (hC'B : C' ≠ B)
    (htanBC_B : dotProduct (M.mulVec (affineToProj A')) (affineToProj B) = 0)
    (htanBC_C : dotProduct (M.mulVec (affineToProj A')) (affineToProj C) = 0)
    (htanCA_C : dotProduct (M.mulVec (affineToProj B')) (affineToProj C) = 0)
    (htanCA_A : dotProduct (M.mulVec (affineToProj B')) (affineToProj A) = 0)
    (htanAB_A : dotProduct (M.mulVec (affineToProj C')) (affineToProj A) = 0)
    (htanAB_B : dotProduct (M.mulVec (affineToProj C')) (affineToProj B) = 0) :
    ∃ p q r c : ℝ,
      p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ q + r ≠ 0 ∧ r + p ≠ 0 ∧ p + q ≠ 0 ∧ c ≠ 0 ∧
      A' = baryPoint A B C 0 q r ∧
      B' = baryPoint A B C p 0 r ∧
      C' = baryPoint A B C p q 0 ∧
      M = c • inscribedConicProjMatrix h p q r ∧
      Matrix.det ![baryLineToProj h 0 r (-q), baryLineToProj h (-r) 0 p,
        baryLineToProj h q (-p) 0] = 0 ∧
      (p + q + r ≠ 0 →
        baryPoint A B C p q r ∈ line[ℝ, A, A'] ∧
        baryPoint A B C p q r ∈ line[ℝ, B, B'] ∧
        baryPoint A B C p q r ∈ line[ℝ, C, C']) := by
  obtain ⟨wA, hwA, hvA, hA'line⟩ := mem_line_pair_ne_coords hA'mem hA'B hA'C
  obtain ⟨uB, huB, hwB, hB'line⟩ := mem_line_pair_ne_coords hB'mem hB'C hB'A
  obtain ⟨vC, hvC, huC, hC'line⟩ := mem_line_pair_ne_coords hC'mem hC'A hC'B
  set vA : ℝ := 1 - wA; set wB : ℝ := 1 - uB; set uC : ℝ := 1 - vC
  have hA'eq : A' = baryPoint A B C 0 vA wA := hA'line.trans (lineMap_eq_baryPoint_BC A B C wA)
  have hB'eq : B' = baryPoint A B C uB 0 wB := hB'line.trans (lineMap_eq_baryPoint_CA A B C uB)
  have hC'eq : C' = baryPoint A B C uC vC 0 := hC'line.trans (lineMap_eq_baryPoint_AB A B C vC)
  have hsA : (0 : ℝ) + vA + wA = 1 := by ring
  have hsB : uB + 0 + wB = 1 := by ring
  have hsC : uC + vC + 0 = 1 := by ring
  let T := baryBasisMatrix h
  let N := Tᵀ * M * T
  have hNsym : ∀ i j, N j i = N i j := baryMatrix_isSymm h hMsym
  have hNdet : N.det ≠ 0 := by
    simp only [N, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero (baryBasisMatrix_det_ne_zero h) hMdet)
      (baryBasisMatrix_det_ne_zero h)
  have h1A : (0 : ℝ) + vA + wA ≠ 0 := hsA ▸ one_ne_zero
  have h1B : uB + 0 + wB ≠ 0 := hsB ▸ one_ne_zero
  have h1C : uC + vC + 0 ≠ 0 := hsC ▸ one_ne_zero
  have hBC_B' : dotProduct (M.mulVec (affineToProj (baryPoint A B C 0 vA wA)))
      (affineToProj (baryPoint A B C 0 1 0)) = 0 := by rwa [← hA'eq, baryPoint_zero_one_zero]
  have hBC_C' : dotProduct (M.mulVec (affineToProj (baryPoint A B C 0 vA wA)))
      (affineToProj (baryPoint A B C 0 0 1)) = 0 := by rwa [← hA'eq, baryPoint_zero_zero_one]
  have hCA_A' : dotProduct (M.mulVec (affineToProj (baryPoint A B C uB 0 wB)))
      (affineToProj (baryPoint A B C 1 0 0)) = 0 := by rwa [← hB'eq, baryPoint_one_zero_zero]
  have hCA_C' : dotProduct (M.mulVec (affineToProj (baryPoint A B C uB 0 wB)))
      (affineToProj (baryPoint A B C 0 0 1)) = 0 := by rwa [← hB'eq, baryPoint_zero_zero_one]
  have hAB_A' : dotProduct (M.mulVec (affineToProj (baryPoint A B C uC vC 0)))
      (affineToProj (baryPoint A B C 1 0 0)) = 0 := by rwa [← hC'eq, baryPoint_one_zero_zero]
  have hAB_B' : dotProduct (M.mulVec (affineToProj (baryPoint A B C uC vC 0)))
      (affineToProj (baryPoint A B C 0 1 0)) = 0 := by rwa [← hC'eq, baryPoint_zero_one_zero]
  have e1 : N 1 1 * vA + N 1 2 * wA = 0 := by
    have h1 : dotProduct (N.mulVec ![0, vA, wA]) ![0, 1, 0] = 0 :=
      baryMatrix_polar_eq h h1A (by norm_num) hBC_B'
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h1
  have e2 : N 1 2 * vA + N 2 2 * wA = 0 := by
    have h1 : dotProduct (N.mulVec ![0, vA, wA]) ![0, 0, 1] = 0 :=
      baryMatrix_polar_eq h h1A (by norm_num) hBC_C'
    simpa [mulVec, dotProduct, Fin.sum_univ_three, hNsym 1 2] using h1
  have e3 : N 0 0 * uB + N 0 2 * wB = 0 := by
    have h1 : dotProduct (N.mulVec ![uB, 0, wB]) ![1, 0, 0] = 0 :=
      baryMatrix_polar_eq h h1B (by norm_num) hCA_A'
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h1
  have e4 : N 0 2 * uB + N 2 2 * wB = 0 := by
    have h1 : dotProduct (N.mulVec ![uB, 0, wB]) ![0, 0, 1] = 0 :=
      baryMatrix_polar_eq h h1B (by norm_num) hCA_C'
    simpa [mulVec, dotProduct, Fin.sum_univ_three, hNsym 0 2] using h1
  have e5 : N 0 0 * uC + N 0 1 * vC = 0 := by
    have h1 : dotProduct (N.mulVec ![uC, vC, 0]) ![1, 0, 0] = 0 :=
      baryMatrix_polar_eq h h1C (by norm_num) hAB_A'
    simpa [mulVec, dotProduct, Fin.sum_univ_three] using h1
  have e6 : N 0 1 * uC + N 1 1 * vC = 0 := by
    have h1 : dotProduct (N.mulVec ![uC, vC, 0]) ![0, 1, 0] = 0 :=
      baryMatrix_polar_eq h h1C (by norm_num) hAB_B'
    simpa [mulVec, dotProduct, Fin.sum_univ_three, hNsym 0 1] using h1
  have hsq12 : N 1 1 * N 2 2 = N 1 2 ^ 2 := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination N 2 2 * e1 - N 1 2 * e2 : vA * (N 1 1 * N 2 2 - N 1 2 ^ 2) = 0)).resolve_left
    hvA
  have hsq02 : N 0 0 * N 2 2 = N 0 2 ^ 2 := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination N 2 2 * e3 - N 0 2 * e4 : uB * (N 0 0 * N 2 2 - N 0 2 ^ 2) = 0)).resolve_left
    huB
  have hsq01 : N 0 0 * N 1 1 = N 0 1 ^ 2 := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination N 1 1 * e5 - N 0 1 * e6 : uC * (N 0 0 * N 1 1 - N 0 1 ^ 2) = 0)).resolve_left
    huC
  have hN00 : N 0 0 ≠ 0 := fun h0 ↦ hNdet <| by
    have h01 : N 0 1 = 0 := sq_eq_zero_iff.mp (by rw [← hsq01, h0, zero_mul])
    have h02 : N 0 2 = 0 := sq_eq_zero_iff.mp (by rw [← hsq02, h0, zero_mul])
    rw [det_fin_three, hNsym 0 1, hNsym 0 2, h0, h01, h02]; ring
  have hN11 : N 1 1 ≠ 0 := fun h0 ↦ hNdet <| by
    have h01 : N 0 1 = 0 := sq_eq_zero_iff.mp (by rw [← hsq01, h0, mul_zero])
    have h12 : N 1 2 = 0 := sq_eq_zero_iff.mp (by rw [← hsq12, h0, zero_mul])
    rw [det_fin_three, hNsym 0 1, hNsym 1 2, h0, h01, h12]; ring
  have hN22 : N 2 2 ≠ 0 := fun h0 ↦ hNdet <| by
    have h02 : N 0 2 = 0 := sq_eq_zero_iff.mp (by rw [← hsq02, h0, mul_zero])
    have h12 : N 1 2 = 0 := sq_eq_zero_iff.mp (by rw [← hsq12, h0, mul_zero])
    rw [det_fin_three, hNsym 0 2, hNsym 1 2, h0, h02, h12]; ring
  set p := N 1 2; set q := N 0 2; set r := N 0 1
  have hp : p ≠ 0 := fun h0 ↦ mul_ne_zero hN11 hN22 (by rw [hsq12, h0]; norm_num)
  have hq : q ≠ 0 := fun h0 ↦ mul_ne_zero hN00 hN22 (by rw [hsq02, h0]; norm_num)
  have hr : r ≠ 0 := fun h0 ↦ mul_ne_zero hN00 hN11 (by rw [hsq01, h0]; norm_num)
  have hprod : r * q * p = -(N 0 0 * N 1 1 * N 2 2) := by
    have hsq : (r * q * p) ^ 2 = (N 0 0 * N 1 1 * N 2 2) ^ 2 := by
      calc (r * q * p) ^ 2 = r ^ 2 * q ^ 2 * p ^ 2 := by ring
        _ = (N 0 0 * N 1 1) * (N 0 0 * N 2 2) * (N 1 1 * N 2 2) := by
            rw [← hsq01, ← hsq02, ← hsq12]
        _ = (N 0 0 * N 1 1 * N 2 2) ^ 2 := by ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exfalso; apply hNdet
      dsimp only [p, q, r] at hpos
      rw [det_fin_three, hNsym 0 1, hNsym 0 2, hNsym 1 2]
      linear_combination 2 * hpos + N 0 0 * hsq12 + N 1 1 * hsq02 + N 2 2 * hsq01
    · exact hneg
  have hratA : vA * r = wA * q := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination -vA * p * hsq01 - wA * hprod + N 0 0 * N 1 1 * e2 :
      (r * p) * (vA * r - wA * q) = 0)).resolve_left (mul_ne_zero hr hp)
  have hratB : uB * r = wB * p := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination -uB * q * hsq01 - wB * hprod + N 0 0 * N 1 1 * e4 :
      (r * q) * (uB * r - wB * p) = 0)).resolve_left (mul_ne_zero hr hq)
  have hratC : uC * q = vC * p := sub_eq_zero.mp <| (mul_eq_zero.mp (by
    linear_combination -uC * r * hsq02 - vC * hprod + N 0 0 * N 2 2 * e6 :
      (q * r) * (uC * q - vC * p) = 0)).resolve_left (mul_ne_zero hq hr)
  have hqr : q + r ≠ 0 := fun h0 ↦ hr <| by
    have hmul : wA * (q + r) = r := by linear_combination -hratA + r * hsA
    rw [h0, mul_zero] at hmul; exact hmul.symm
  have hrp : r + p ≠ 0 := fun h0 ↦ hr <| by
    have hmul : wB * (r + p) = r := by linear_combination -hratB + r * hsB
    rw [h0, mul_zero] at hmul; exact hmul.symm
  have hpq : p + q ≠ 0 := fun h0 ↦ hq <| by
    have hmul : vC * (p + q) = q := by linear_combination -hratC + q * hsC
    rw [h0, mul_zero] at hmul; exact hmul.symm
  have hsumA' : (0 : ℝ) + q + r ≠ 0 := by rwa [zero_add]
  have hsumB' : p + 0 + r ≠ 0 := by rwa [add_zero, add_comm]
  have hsumC' : p + q + 0 ≠ 0 := by rwa [add_zero]
  have hA'bary : A' = baryPoint A B C 0 q r := hA'eq.trans <|
    baryPoint_eq_from_ratio h hsumA' h1A (div_ne_zero hq hvA) (by ring)
      (div_mul_cancel₀ q hvA).symm
      (by rw [div_mul_eq_mul_div, eq_div_iff hvA]; linear_combination hratA)
  have hB'bary : B' = baryPoint A B C p 0 r := hB'eq.trans <|
    baryPoint_eq_from_ratio h hsumB' h1B (div_ne_zero hp huB)
      (div_mul_cancel₀ p huB).symm (by ring)
      (by rw [div_mul_eq_mul_div, eq_div_iff huB]; linear_combination hratB)
  have hC'bary : C' = baryPoint A B C p q 0 := hC'eq.trans <|
    baryPoint_eq_from_ratio h hsumC' h1C (div_ne_zero hp huC)
      (div_mul_cancel₀ p huC).symm
      (by rw [div_mul_eq_mul_div, eq_div_iff huC]; linear_combination hratC) (by ring)
  obtain ⟨c, hcM⟩ := (existsUnique_inscribedConicProjMatrix_up_to_scale h hq hr hqr hrp hpq hMsym
    (hA'bary ▸ htanBC_B) (hA'bary ▸ htanBC_C) (hB'bary ▸ htanCA_C) (hB'bary ▸ htanCA_A)
    (hC'bary ▸ htanAB_A) (hC'bary ▸ htanAB_B)).exists
  have hc : c ≠ 0 := fun hc0 ↦ hMdet <| by rw [hcM, hc0, zero_smul, Matrix.det_zero]
  have hproj_det : Matrix.det ![baryLineToProj h 0 r (-q),
      baryLineToProj h (-r) 0 p, baryLineToProj h q (-p) 0] = 0 := by
    simp only [baryLineToProj_def]; rw [det_mulVec_rows]
    have hskew : Matrix.det ![![(0 : ℝ), r, -q], ![-r, 0, p], ![q, -p, 0]] = 0 := by
      change (Matrix.of ![![(0 : ℝ), r, -q], ![-r, 0, p], ![q, -p, 0]]).det = 0
      rw [det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
    rw [hskew, mul_zero]
  refine ⟨p, q, r, c, hp, hq, hr, hqr, hrp, hpq, hc, hA'bary, hB'bary, hC'bary, hcM, hproj_det,
    fun hpqr ↦ ?_⟩
  have hAA' : baryPoint A B C 1 0 0 ≠ baryPoint A B C 0 q r := fun heq ↦ by
    obtain ⟨k, _, hk, _⟩ := (baryPoint_eq_baryPoint_iff h (by norm_num) hsumA').mp heq; linarith
  have hBB' : baryPoint A B C 0 1 0 ≠ baryPoint A B C p 0 r := fun heq ↦ by
    obtain ⟨k, _, _, hk, _⟩ := (baryPoint_eq_baryPoint_iff h (by norm_num) hsumB').mp heq; linarith
  have hCC' : baryPoint A B C 0 0 1 ≠ baryPoint A B C p q 0 := fun heq ↦ by
    obtain ⟨k, _, _, _, hk⟩ := (baryPoint_eq_baryPoint_iff h (by norm_num) hsumC').mp heq; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hA'bary]; nth_rw 1 [← baryPoint_one_zero_zero A B C]
    rw [← baryLine_baryCross_eq_line h (by norm_num) hsumA' hAA', baryPoint_mem_baryLine_iff h hpqr]
    simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]; ring
  · rw [hB'bary]; nth_rw 1 [← baryPoint_zero_one_zero A B C]
    rw [← baryLine_baryCross_eq_line h (by norm_num) hsumB' hBB', baryPoint_mem_baryLine_iff h hpqr]
    simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]; ring
  · rw [hC'bary]; nth_rw 1 [← baryPoint_zero_zero_one A B C]
    rw [← baryLine_baryCross_eq_line h (by norm_num) hsumC' hCC', baryPoint_mem_baryLine_iff h hpqr]
    simp only [baryCross_fst, baryCross_snd_fst, baryCross_snd_snd]; ring

/-- Sharpness of `isConicCenter_inscribedConicProjMatrix`: when $p, q, r \ne 0$ satisfy
$p q + q r + r p = 0$ (an inscribed parabola tangent to the line at infinity), no affine point
$\Omega \in \mathbb{R}^2$ is a center of `inscribedConicProjMatrix h p q r`. -/
theorem not_exists_isConicCenter_of_parabola {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpara : p * q + q * r + r * p = 0) :
    ¬ ∃ Ω : EuclideanSpace ℝ (Fin 2), IsConicCenter (inscribedConicProjMatrix h p q r) Ω := by
  rintro ⟨Ω, hΩ⟩
  obtain ⟨c, _, hΩ⟩ := isConicCenter_iff.mp hΩ
  let T := baryBasisMatrix h
  have hTinv : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr (baryBasisMatrix_det_ne_zero h))
  have hbary_mul : (inscribedConicBaryMatrix p q r).mulVec
      ![p * (q + r), q * (r + p), r * (p + q)] = (-2 * p ^ 2 * q ^ 2 * r ^ 2) • ![1, 1, 1] := by
    ext i; fin_cases i <;>
      simp [inscribedConicBaryMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  set v := baryToProj h (p * (q + r)) (q * (r + p)) (r * (p + q))
  have hv_polar : (inscribedConicProjMatrix h p q r).mulVec v =
      (-2 * p ^ 2 * q ^ 2 * r ^ 2) • ![0, 0, 1] := by
    rw [← baryLineToProj_one_one_one h]; dsimp only [v]
    rw [baryToProj_def, baryLineToProj_def, inscribedConicProjMatrix_def]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [show (baryBasisMatrix h)⁻¹ * baryBasisMatrix h = 1 from hTinv, Matrix.mul_one,
      ← mulVec_mulVec, hbary_mul, mulVec_smul]
  have hdot_left : dotProduct (affineToProj Ω) ((inscribedConicProjMatrix h p q r).mulVec v) =
      -2 * p ^ 2 * q ^ 2 * r ^ 2 := by
    rw [hv_polar, dotProduct_smul, smul_eq_mul]; simp [dotProduct, Fin.sum_univ_three]
  have hdot_symm : dotProduct (affineToProj Ω) ((inscribedConicProjMatrix h p q r).mulVec v) =
      dotProduct ((inscribedConicProjMatrix h p q r).mulVec (affineToProj Ω)) v := by
    calc dotProduct (affineToProj Ω) ((inscribedConicProjMatrix h p q r).mulVec v)
        = dotProduct (vecMul (affineToProj Ω) (inscribedConicProjMatrix h p q r)) v :=
            dotProduct_mulVec _ _ _
      _ = dotProduct ((inscribedConicProjMatrix h p q r)ᵀ.mulVec (affineToProj Ω)) v := by
            rw [mulVec_transpose]
      _ = dotProduct ((inscribedConicProjMatrix h p q r).mulVec (affineToProj Ω)) v := by
            rw [(inscribedConicProjMatrix_isSymm h p q r).eq]
  have hdot_right : dotProduct ((inscribedConicProjMatrix h p q r).mulVec (affineToProj Ω)) v =
      0 := by
    rw [hΩ, ← baryLineToProj_one_one_one h, smul_dotProduct, smul_eq_mul,
      dotProduct_baryLineToProj_baryToProj]
    linear_combination 2 * c * hpara
  have hzero : -2 * p ^ 2 * q ^ 2 * r ^ 2 = 0 := hdot_left.symm.trans (hdot_symm.trans hdot_right)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp))
    (pow_ne_zero 2 hq)) (pow_ne_zero 2 hr) hzero

/-- **Theorem `\ref{thm:perspector}`**: whenever $p, q, r \ne 0$, $p + q + r \ne 0$, and
$p q + q r + r p \ne 0$, the center of `inscribedConicProjMatrix h p q r` is the complement of the
isotomic conjugate of its perspector $\mathrm{bary}_{A,B,C}(p, q, r)$. -/
theorem isConicCenter_inscribedConicProjMatrix {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {p q r : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hpqr : p + q + r ≠ 0) (hsteiner : p * q + q * r + r * p ≠ 0) :
    IsConicCenter (inscribedConicProjMatrix h p q r)
      (complement A B C (isotomicConjugate h (baryPoint A B C p q r))) := by
  have hsum : q * r + p * r + p * q ≠ 0 := by convert hsteiner using 1; ring
  have hcenter_eq : complement A B C (isotomicConjugate h (baryPoint A B C p q r)) =
      baryPoint A B C (p * (q + r)) (q * (r + p)) (r * (p + q)) := by
    rw [isotomicConjugate_baryPoint h hpqr, complement_baryPoint A B C hsum]; congr 1 <;> ring
  have hwsum : p * (q + r) + q * (r + p) + r * (p + q) = 2 * (p * q + q * r + r * p) := by ring
  have hwsum_ne : p * (q + r) + q * (r + p) + r * (p + q) ≠ 0 := by
    rw [hwsum]; exact mul_ne_zero two_ne_zero hsteiner
  have hbary_mul : (inscribedConicBaryMatrix p q r).mulVec
      ![p * (q + r), q * (r + p), r * (p + q)] = (-2 * p ^ 2 * q ^ 2 * r ^ 2) • ![1, 1, 1] := by
    ext i; fin_cases i <;>
      simp [inscribedConicBaryMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  let T := baryBasisMatrix h
  have hTinv : T⁻¹ * T = 1 :=
    Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr (baryBasisMatrix_det_ne_zero h))
  rw [isConicCenter_iff]
  refine ⟨-(p ^ 2 * q ^ 2 * r ^ 2) / (p * q + q * r + r * p),
    div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp)
      (pow_ne_zero 2 hq)) (pow_ne_zero 2 hr))) hsteiner, ?_⟩
  rw [hcenter_eq]
  have h1 := congrArg ((inscribedConicProjMatrix h p q r).mulVec)
    (baryToProj_eq_smul_affineToProj h hwsum_ne)
  have hconj : (inscribedConicProjMatrix h p q r).mulVec
      (baryToProj h (p * (q + r)) (q * (r + p)) (r * (p + q))) =
      (-2 * p ^ 2 * q ^ 2 * r ^ 2) • baryLineToProj h 1 1 1 := by
    rw [baryToProj_def, baryLineToProj_def, inscribedConicProjMatrix_def]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
    rw [show (baryBasisMatrix h)⁻¹ * baryBasisMatrix h = 1 from hTinv, Matrix.mul_one,
      ← mulVec_mulVec, hbary_mul, mulVec_smul]
  rw [mulVec_smul, hconj, baryLineToProj_one_one_one, hwsum] at h1
  have h2 := congrArg (fun v : Fin 3 → ℝ ↦ (2 * (p * q + q * r + r * p))⁻¹ • v) h1
  simp only [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hsteiner), one_smul] at h2
  rw [← h2]; congr 1; field_simp [hsteiner]

/-- Projective $3 \times 3$ matrix of the orthic conic of an affinely independent triangle
$(A, B, C)$, touching the sidelines at the altitude feet $A_h, B_h, C_h$. -/
noncomputable def orthicConicProjMatrix {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : Matrix (Fin 3) (Fin 3) ℝ :=
  inscribedConicProjMatrix h (innerFactorB A B C * innerFactorC A B C)
    (innerFactorC A B C * innerFactorA A B C) (innerFactorA A B C * innerFactorB A B C)

/-- Definitional unfolding of `orthicConicProjMatrix`. -/
theorem orthicConicProjMatrix_def {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    orthicConicProjMatrix h =
      inscribedConicProjMatrix h (innerFactorB A B C * innerFactorC A B C)
        (innerFactorC A B C * innerFactorA A B C)
        (innerFactorA A B C * innerFactorB A B C) := by rfl

/-- `orthicConicProjMatrix h` is symmetric. -/
theorem orthicConicProjMatrix_isSymm {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : (orthicConicProjMatrix h).IsSymm :=
  inscribedConicProjMatrix_isSymm h _ _ _

/-- `orthicConicProjMatrix h` is nonsingular for any non-right triangle $(A, B, C)$. -/
theorem orthicConicProjMatrix_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    (orthicConicProjMatrix h).det ≠ 0 := by
  obtain ⟨hA, hB, hC⟩ := isNonRightTriangle_iff.mp hnr
  exact inscribedConicProjMatrix_det_ne_zero h (mul_ne_zero hB hC) (mul_ne_zero hC hA)
    (mul_ne_zero hA hB)

/-- The orthic conic touches the three sidelines of $\triangle ABC$ at the altitude feet
$A_h, B_h, C_h$. -/
theorem orthicConicProjMatrix_tangent_sides {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    IsTangentToConic (orthicConicProjMatrix h) (baryLineToProj h 1 0 0) ∧
    IsTangentToConic (orthicConicProjMatrix h) (baryLineToProj h 0 1 0) ∧
    IsTangentToConic (orthicConicProjMatrix h) (baryLineToProj h 0 0 1) ∧
    IsOnConic (orthicConicProjMatrix h) (affineToProj (baryAltitudeFootA A B C)) ∧
    IsOnConic (orthicConicProjMatrix h) (affineToProj (baryAltitudeFootB A B C)) ∧
    IsOnConic (orthicConicProjMatrix h) (affineToProj (baryAltitudeFootC A B C)) := by
  obtain ⟨hA, hB, hC⟩ := isNonRightTriangle_iff.mp hnr
  have ha2 : ‖B -ᵥ C‖ ^ 2 ≠ 0 :=
    (dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) B C ▸ dist_sq_BC_pos h).ne'
  have hb2 : ‖C -ᵥ A‖ ^ 2 ≠ 0 :=
    (dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) C A ▸ dist_sq_CA_pos h).ne'
  have hc2 : ‖A -ᵥ B‖ ^ 2 ≠ 0 :=
    (dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) A B ▸ dist_sq_AB_pos h).ne'
  have hqr : innerFactorC A B C * innerFactorA A B C +
      innerFactorA A B C * innerFactorB A B C ≠ 0 := by
    have heq : innerFactorC A B C * innerFactorA A B C + innerFactorA A B C * innerFactorB A B C =
        innerFactorA A B C * ‖B -ᵥ C‖ ^ 2 := by
      linear_combination innerFactorA A B C * innerFactorB_add_innerFactorC A B C
    rw [heq]; exact mul_ne_zero hA ha2
  have hrp : innerFactorA A B C * innerFactorB A B C +
      innerFactorB A B C * innerFactorC A B C ≠ 0 := by
    have heq : innerFactorA A B C * innerFactorB A B C + innerFactorB A B C * innerFactorC A B C =
        innerFactorB A B C * ‖C -ᵥ A‖ ^ 2 := by
      linear_combination innerFactorB A B C * innerFactorC_add_innerFactorA A B C
    rw [heq]; exact mul_ne_zero hB hb2
  have hpq : innerFactorB A B C * innerFactorC A B C +
      innerFactorC A B C * innerFactorA A B C ≠ 0 := by
    have heq : innerFactorB A B C * innerFactorC A B C + innerFactorC A B C * innerFactorA A B C =
        innerFactorC A B C * ‖A -ᵥ B‖ ^ 2 := by
      linear_combination innerFactorC A B C * innerFactorA_add_innerFactorB A B C
    rw [heq]; exact mul_ne_zero hC hc2
  obtain ⟨ht1, ht2, ht3, ho1, ho2, ho3, _⟩ := inscribedConicProjMatrix_tangent_sides h
    (mul_ne_zero hB hC) (mul_ne_zero hC hA) (mul_ne_zero hA hB) hqr hrp hpq
  have hfA : baryPoint A B C 0 (innerFactorC A B C * innerFactorA A B C)
      (innerFactorA A B C * innerFactorB A B C) = baryAltitudeFootA A B C := by
    rw [baryAltitudeFootA_def,
      ← baryPoint_smul A B C hA 0 (innerFactorC A B C) (innerFactorB A B C)]
    congr 1 <;> ring
  have hfB : baryPoint A B C (innerFactorB A B C * innerFactorC A B C) 0
      (innerFactorA A B C * innerFactorB A B C) = baryAltitudeFootB A B C := by
    rw [baryAltitudeFootB_def,
      ← baryPoint_smul A B C hB (innerFactorC A B C) 0 (innerFactorA A B C)]
    congr 1 <;> ring
  have hfC : baryPoint A B C (innerFactorB A B C * innerFactorC A B C)
      (innerFactorC A B C * innerFactorA A B C) 0 = baryAltitudeFootC A B C := by
    rw [baryAltitudeFootC_def,
      ← baryPoint_smul A B C hC (innerFactorB A B C) (innerFactorA A B C) 0]
    congr 1 <;> ring
  exact ⟨ht1, ht2, ht3, hfA ▸ ho1, hfB ▸ ho2, hfC ▸ ho3⟩

/-- **Theorem `\ref{thm:ortic}`**: the orthic conic of a non-right triangle $(A, B, C)$ is
centered at the Lemoine (symmedian) point $K$. -/
theorem isConicCenter_orthicConicProjMatrix {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    IsConicCenter (orthicConicProjMatrix h) (symmedianPoint A B C) := by
  obtain ⟨hA, hB, hC⟩ := isNonRightTriangle_iff.mp hnr
  set sA := innerFactorA A B C; set sB := innerFactorB A B C; set sC := innerFactorC A B C
  have hpqr : sB * sC + sC * sA + sA * sB ≠ 0 := (orthocenter_weight_sum_pos h).ne'
  have hsum_s : sA + sB + sC ≠ 0 := by
    have h1 := innerFactorB_add_innerFactorC A B C
    have h2 := innerFactorC_add_innerFactorA A B C
    have h3 := innerFactorA_add_innerFactorB A B C
    have ha := dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) B C ▸ dist_sq_BC_pos h
    have hb := dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) C A ▸ dist_sq_CA_pos h
    have hc := dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) A B ▸ dist_sq_AB_pos h
    linarith
  have hsteiner : (sB * sC) * (sC * sA) + (sC * sA) * (sA * sB) + (sA * sB) * (sB * sC) ≠ 0 := by
    have heq : (sB * sC) * (sC * sA) + (sC * sA) * (sA * sB) + (sA * sB) * (sB * sC) =
        sA * sB * sC * (sA + sB + sC) := by ring
    rw [heq]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB) hC) hsum_s
  have hcenter := isConicCenter_inscribedConicProjMatrix h
    (mul_ne_zero hB hC) (mul_ne_zero hC hA) (mul_ne_zero hA hB) hpqr hsteiner
  have hsum2 : (sC * sA) * (sA * sB) + (sB * sC) * (sA * sB) + (sB * sC) * (sC * sA) ≠ 0 := by
    convert hsteiner using 1; ring
  have hK : complement A B C (isotomicConjugate h (baryPoint A B C (sB * sC) (sC * sA) (sA * sB))) =
      symmedianPoint A B C := by
    rw [isotomicConjugate_baryPoint h hpqr, complement_baryPoint A B C hsum2, symmedianPoint_def,
      ← baryPoint_smul A B C (mul_ne_zero (mul_ne_zero hA hB) hC)
        (‖B -ᵥ C‖ ^ 2) (‖C -ᵥ A‖ ^ 2) (‖A -ᵥ B‖ ^ 2)]
    have ha : (sB * sC) * (sA * sB) + (sB * sC) * (sC * sA) = sA * sB * sC * ‖B -ᵥ C‖ ^ 2 := by
      linear_combination sA * sB * sC * innerFactorB_add_innerFactorC A B C
    have hb : (sB * sC) * (sC * sA) + (sC * sA) * (sA * sB) = sA * sB * sC * ‖C -ᵥ A‖ ^ 2 := by
      linear_combination sA * sB * sC * innerFactorC_add_innerFactorA A B C
    have hc : (sC * sA) * (sA * sB) + (sB * sC) * (sA * sB) = sA * sB * sC * ‖A -ᵥ B‖ ^ 2 := by
      linear_combination sA * sB * sC * innerFactorA_add_innerFactorB A B C
    rw [ha, hb, hc]
  rwa [hK] at hcenter

/-- Projective $3 \times 3$ matrix of the Steiner inellipse of an affinely independent triangle
$(A, B, C)$, tangent to the sidelines at their midpoints and centered at the centroid $G$. -/
noncomputable def steinerInconicProjMatrix {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : Matrix (Fin 3) (Fin 3) ℝ :=
  inscribedConicProjMatrix h 1 1 1

/-- Definitional unfolding of `steinerInconicProjMatrix`. -/
theorem steinerInconicProjMatrix_def {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    steinerInconicProjMatrix h = inscribedConicProjMatrix h 1 1 1 := by rfl

/-- `steinerInconicProjMatrix h` is symmetric. -/
theorem steinerInconicProjMatrix_isSymm {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : (steinerInconicProjMatrix h).IsSymm :=
  inscribedConicProjMatrix_isSymm h 1 1 1

/-- `steinerInconicProjMatrix h` is nonsingular. -/
theorem steinerInconicProjMatrix_det_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : (steinerInconicProjMatrix h).det ≠ 0 :=
  inscribedConicProjMatrix_det_ne_zero h one_ne_zero one_ne_zero one_ne_zero

/-- The Steiner inellipse touches the three sidelines at `sideMidpointA`, `sideMidpointB`, and
`sideMidpointC`. -/
theorem steinerInconicProjMatrix_tangent_sides {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    IsTangentToConic (steinerInconicProjMatrix h) (baryLineToProj h 1 0 0) ∧
    IsTangentToConic (steinerInconicProjMatrix h) (baryLineToProj h 0 1 0) ∧
    IsTangentToConic (steinerInconicProjMatrix h) (baryLineToProj h 0 0 1) ∧
    IsOnConic (steinerInconicProjMatrix h) (affineToProj (sideMidpointA A B C)) ∧
    IsOnConic (steinerInconicProjMatrix h) (affineToProj (sideMidpointB A B C)) ∧
    IsOnConic (steinerInconicProjMatrix h) (affineToProj (sideMidpointC A B C)) := by
  obtain ⟨ht1, ht2, ht3, ho1, ho2, ho3, _⟩ := inscribedConicProjMatrix_tangent_sides h
    one_ne_zero one_ne_zero one_ne_zero (by norm_num) (by norm_num) (by norm_num)
  rw [sideMidpointA_eq_baryPoint, sideMidpointB_eq_baryPoint, sideMidpointC_eq_baryPoint]
  exact ⟨ht1, ht2, ht3, ho1, ho2, ho3⟩

/-- The Steiner inellipse is centered at the affine centroid `baryPoint A B C 1 1 1`. -/
theorem isConicCenter_steinerInconicProjMatrix {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) :
    IsConicCenter (steinerInconicProjMatrix h) (baryPoint A B C 1 1 1) := by
  have hcenter := isConicCenter_inscribedConicProjMatrix h
    one_ne_zero one_ne_zero one_ne_zero (by norm_num) (by norm_num)
  have hG : complement A B C (isotomicConjugate h (baryPoint A B C 1 1 1)) =
      baryPoint A B C 1 1 1 := by
    rw [isotomicConjugate_baryPoint h (by norm_num), complement_baryPoint A B C (by norm_num),
      ← baryPoint_smul A B C (by norm_num : (2 : ℝ) ≠ 0) 1 1 1]
    congr 1 <;> ring
  rwa [hG] at hcenter

end InscribedConics

end Papers.arxiv_2201_05631
