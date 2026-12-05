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

/-!
# Orthic Conic Center and Lemoine Hexagon Circumscription

Synthetic and projective proof that the Lemoine point is the unique affine center of the orthic
conic (Theorem 1, `\label{thm:ortic}`), together with the proof that the Lemoine hexagon is
inscribed in Lemoine's second circle of radius $a b c / (a^2 + b^2 + c^2)$ and circumscribes
the orthic conic (Lemma 4, `\label{lemma:ortic_hexagon}`).

## Main declarations
* `thm_ortic_synthetic_unique`, `thm_ortic`: Theorem 1 (`\label{thm:ortic}`), proving both via the
  paper's synthetic argument (`lemma_simedian_mid` + `lemma_polo_tang`) and via barycentric
  projective coordinates that `symmedianPoint A B C` is the unique affine center of the orthic
  conic.
* `lemoineSecondCircleRadius`, `lemoineSecondCircleRadius_def`, `lemoineHexSideBCProj`,
  `lemoineHexSideCAProj`, `lemoineHexSideABProj`, `lemoineHexOppBCProj`, `lemoineHexOppCAProj`,
  `lemoineHexOppABProj`, `lemma_ortic_hexagon`: Lemma 4 (`\label{lemma:ortic_hexagon}`), proving
  that the Lemoine hexagon $[A_1 A_2 C_2 C_1 B_2 B_1]$ is inscribed in Lemoine's second circle of
  radius $a b c / (a^2 + b^2 + c^2)$ and circumscribes the orthic conic (touching the three
  sidelines at the altitude feet $A_h, B_h, C_h$ and the opposite sides at their reflections across
  $K$).

## Source correspondence
* `main.tex` (`arXiv:2201.05631`), Sections 1 and 3:
  - Theorem 1 (`\label{thm:ortic}`, lines 165--168, 251--256): `thm_ortic_synthetic_unique`,
    `thm_ortic`.
  - Lemma 4 (`\label{lemma:ortic_hexagon}`, lines 323--333, 349--350): `lemma_ortic_hexagon`.
-/

public section

open EuclideanGeometry Matrix
open scoped InnerProductSpace Affine Matrix

namespace Papers.arxiv_2201_05631

section OrthicConicAndLemoineHexagon

private theorem baryPoint_ne_of_coord_zero_ne {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {u₁ v₁ w₁ u₂ v₂ w₂ : ℝ} (hs₁ : u₁ + v₁ + w₁ ≠ 0) (hs₂ : u₂ + v₂ + w₂ ≠ 0)
    (i : Fin 3) (hz₁ : ![u₁, v₁, w₁] i = 0) (hz₂ : ![u₂, v₂, w₂] i ≠ 0) :
    baryPoint A B C u₁ v₁ w₁ ≠ baryPoint A B C u₂ v₂ w₂ := by
  intro heq
  rcases (baryPoint_eq_baryPoint_iff h hs₁ hs₂).mp heq with ⟨k, hk, hkx, hky, hkz⟩
  fin_cases i
  · exact hz₂ ((mul_eq_zero.mp (hkx.symm.trans hz₁)).resolve_left hk)
  · exact hz₂ ((mul_eq_zero.mp (hky.symm.trans hz₁)).resolve_left hk)
  · exact hz₂ ((mul_eq_zero.mp (hkz.symm.trans hz₁)).resolve_left hk)

private theorem polar_bary_dot_eq_zero {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {M : Matrix (Fin 3) (Fin 3) ℝ}
    {u v w lu lv lw px py pz k : ℝ} (hsum : u + v + w ≠ 0)
    (hpsum : px + py + pz = 1) (hdot : lu * px + lv * py + lw * pz = 0)
    (hmvec : M.mulVec (baryToProj h u v w) = k • baryLineToProj h lu lv lw) :
    dotProduct (M.mulVec (affineToProj (baryPoint A B C u v w)))
      (affineToProj (baryPoint A B C px py pz)) = 0 := by
  have hpt : affineToProj (baryPoint A B C u v w) = (u + v + w)⁻¹ • baryToProj h u v w := by
    rw [baryToProj_eq_smul_affineToProj h hsum, smul_smul, inv_mul_cancel₀ hsum, one_smul]
  have hbp : affineToProj (baryPoint A B C px py pz) = baryToProj h px py pz := by
    rw [baryToProj_eq_smul_affineToProj h (by rw [hpsum]; exact one_ne_zero), hpsum, one_smul]
  rw [hpt, hbp, mulVec_smul, hmvec, smul_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_baryLineToProj_baryToProj, hdot, mul_zero]

/-- **Theorem 1 (`\label{thm:ortic}`, synthetic uniqueness, `main.tex:251-256`)**: In any
affinely independent non-right triangle $(A, B, C)$, any affine center $O$ of the orthic conic
coincides with `symmedianPoint A B C` by combining `orthicConicProjMatrix_tangent_sides`,
`lemma_polo_tang`, and `lemma_simedian_mid`. -/
theorem thm_ortic_synthetic_unique {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C)
    {O : EuclideanSpace ℝ (Fin 2)} (hO : IsConicCenter (orthicConicProjMatrix h) O) :
    O = symmedianPoint A B C := by
  obtain ⟨hsA, hsB, hsC⟩ := isNonRightTriangle_iff.mp hnr
  set sA := innerFactorA A B C; set sB := innerFactorB A B C; set sC := innerFactorC A B C
  have hMsym := orthicConicProjMatrix_isSymm h
  have hMdet := orthicConicProjMatrix_det_ne_zero h hnr
  obtain ⟨_, _, _, hoA, hoB, hoC⟩ := orthicConicProjMatrix_tangent_sides h hnr
  have ha2 : ‖B -ᵥ C‖ ^ 2 ≠ 0 := (dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) B C ▸
    dist_sq_BC_pos h).ne'
  have hb2 : ‖C -ᵥ A‖ ^ 2 ≠ 0 := (dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) C A ▸
    dist_sq_CA_pos h).ne'
  have hc2 : ‖A -ᵥ B‖ ^ 2 ≠ 0 := (dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) A B ▸
    dist_sq_AB_pos h).ne'
  have hBC := innerFactorB_add_innerFactorC A B C
  have hCA := innerFactorC_add_innerFactorA A B C
  have hAB := innerFactorA_add_innerFactorB A B C
  have hqr : sC * sA + sA * sB ≠ 0 := by
    have heq : sC * sA + sA * sB = sA * ‖B -ᵥ C‖ ^ 2 := by linear_combination sA * hBC
    rw [heq]; exact mul_ne_zero hsA ha2
  have hrp : sA * sB + sB * sC ≠ 0 := by
    have heq : sA * sB + sB * sC = sB * ‖C -ᵥ A‖ ^ 2 := by linear_combination sB * hCA
    rw [heq]; exact mul_ne_zero hsB hb2
  have hpq : sB * sC + sC * sA ≠ 0 := by
    have heq : sB * sC + sC * sA = sC * ‖A -ᵥ B‖ ^ 2 := by linear_combination sC * hAB
    rw [heq]; exact mul_ne_zero hsC hc2
  obtain ⟨_, _, _, _, _, _, hm1, hm2, hm3⟩ := inscribedConicProjMatrix_tangent_sides h
    (mul_ne_zero hsB hsC) (mul_ne_zero hsC hsA) (mul_ne_zero hsA hsB) hqr hrp hpq
  have hfA : baryPoint A B C 0 (sC * sA) (sA * sB) = baryAltitudeFootA A B C := by
    rw [baryAltitudeFootA_def, ← baryPoint_smul A B C hsA 0 sC sB]; congr 1 <;> ring
  have hfB : baryPoint A B C (sB * sC) 0 (sA * sB) = baryAltitudeFootB A B C := by
    rw [baryAltitudeFootB_def, ← baryPoint_smul A B C hsB sC 0 sA]; congr 1 <;> ring
  have hfC : baryPoint A B C (sB * sC) (sC * sA) 0 = baryAltitudeFootC A B C := by
    rw [baryAltitudeFootC_def, ← baryPoint_smul A B C hsC sB sA 0]; congr 1 <;> ring
  have htanBA :
      dotProduct ((orthicConicProjMatrix h).mulVec (affineToProj (baryAltitudeFootB A B C)))
        (affineToProj A) = 0 := by
    rw [orthicConicProjMatrix_def, ← hfB,
      show affineToProj A = affineToProj (baryPoint A B C 1 0 0) by
        rw [baryPoint_one_zero_zero]]
    exact polar_bary_dot_eq_zero h (px := 1) (py := 0) (pz := 0)
      (by have heq : sB * sC + 0 + sA * sB = sA * sB + sB * sC := by ring
          exact heq ▸ hrp) (by norm_num) (by ring) hm2
  have htanCA :
      dotProduct ((orthicConicProjMatrix h).mulVec (affineToProj (baryAltitudeFootC A B C)))
        (affineToProj A) = 0 := by
    rw [orthicConicProjMatrix_def, ← hfC,
      show affineToProj A = affineToProj (baryPoint A B C 1 0 0) by
        rw [baryPoint_one_zero_zero]]
    exact polar_bary_dot_eq_zero h (px := 1) (py := 0) (pz := 0)
      (by simpa only [add_zero] using hpq) (by norm_num) (by ring) hm3
  have htanCB :
      dotProduct ((orthicConicProjMatrix h).mulVec (affineToProj (baryAltitudeFootC A B C)))
        (affineToProj B) = 0 := by
    rw [orthicConicProjMatrix_def, ← hfC,
      show affineToProj B = affineToProj (baryPoint A B C 0 1 0) by
        rw [baryPoint_zero_one_zero]]
    exact polar_bary_dot_eq_zero h (px := 0) (py := 1) (pz := 0)
      (by simpa only [add_zero] using hpq) (by norm_num) (by ring) hm3
  have htanAB :
      dotProduct ((orthicConicProjMatrix h).mulVec (affineToProj (baryAltitudeFootA A B C)))
        (affineToProj B) = 0 := by
    rw [orthicConicProjMatrix_def, ← hfA,
      show affineToProj B = affineToProj (baryPoint A B C 0 1 0) by
        rw [baryPoint_zero_one_zero]]
    exact polar_bary_dot_eq_zero h (px := 0) (py := 1) (pz := 0)
      (by have heq : 0 + sC * sA + sA * sB = sC * sA + sA * sB := by ring
          exact heq ▸ hqr) (by norm_num) (by ring) hm1
  have htanAC :
      dotProduct ((orthicConicProjMatrix h).mulVec (affineToProj (baryAltitudeFootA A B C)))
        (affineToProj C) = 0 := by
    rw [orthicConicProjMatrix_def, ← hfA,
      show affineToProj C = affineToProj (baryPoint A B C 0 0 1) by
        rw [baryPoint_zero_zero_one]]
    exact polar_bary_dot_eq_zero h (px := 0) (py := 0) (pz := 1)
      (by have heq : 0 + sC * sA + sA * sB = sC * sA + sA * sB := by ring
          exact heq ▸ hqr) (by norm_num) (by ring) hm1
  have htanBC :
      dotProduct ((orthicConicProjMatrix h).mulVec (affineToProj (baryAltitudeFootB A B C)))
        (affineToProj C) = 0 := by
    rw [orthicConicProjMatrix_def, ← hfB,
      show affineToProj C = affineToProj (baryPoint A B C 0 0 1) by
        rw [baryPoint_zero_zero_one]]
    exact polar_bary_dot_eq_zero h (px := 0) (py := 0) (pz := 1)
      (by have heq : sB * sC + 0 + sA * sB = sA * sB + sB * sC := by ring
          exact heq ▸ hrp) (by norm_num) (by ring) hm2
  have hne_BC : baryAltitudeFootB A B C ≠ baryAltitudeFootC A B C := by
    rw [baryAltitudeFootB_def, baryAltitudeFootC_def]
    exact baryPoint_ne_of_coord_zero_ne h
      (by rw [add_zero, innerFactorC_add_innerFactorA]; exact hb2)
      (by rw [add_zero, add_comm, innerFactorA_add_innerFactorB]; exact hc2) 1 rfl hsA
  have hne_CA : baryAltitudeFootC A B C ≠ baryAltitudeFootA A B C := by
    rw [baryAltitudeFootC_def, baryAltitudeFootA_def]
    exact baryPoint_ne_of_coord_zero_ne h
      (by rw [add_zero, add_comm, innerFactorA_add_innerFactorB]; exact hc2)
      (by rw [zero_add, add_comm, innerFactorB_add_innerFactorC]; exact ha2) 2 rfl hsB
  have hne_AB : baryAltitudeFootA A B C ≠ baryAltitudeFootB A B C := by
    rw [baryAltitudeFootA_def, baryAltitudeFootB_def]
    exact baryPoint_ne_of_coord_zero_ne h
      (by rw [zero_add, add_comm, innerFactorB_add_innerFactorC]; exact ha2)
      (by rw [add_zero, innerFactorC_add_innerFactorA]; exact hb2) 0 rfl hsC
  have hOA : O ∈ line[ℝ, A, orthicMidpointA A B C] := by
    rw [orthicMidpointA_def]
    exact mem_line_midpoint_of_polo_tang hMsym hMdet hne_BC hO hoB hoC htanBA htanCA
  have hOB : O ∈ line[ℝ, B, orthicMidpointB A B C] := by
    rw [orthicMidpointB_def]
    exact mem_line_midpoint_of_polo_tang hMsym hMdet hne_CA hO hoC hoA htanCB htanAB
  have hOC : O ∈ line[ℝ, C, orthicMidpointC A B C] := by
    rw [orthicMidpointC_def]
    exact mem_line_midpoint_of_polo_tang hMsym hMdet hne_AB hO hoA hoB htanAC htanBC
  obtain ⟨X, _, huniq⟩ := lemma_simedian_mid h hnr
  have hKA : symmedianPoint A B C ∈ line[ℝ, A, orthicMidpointA A B C] := by
    rw [line_orthicMidpointA_eq_symmedianLineA h hsA, symmedianLineA_def]
    exact right_mem_affineSpan_pair ℝ A _
  have hKB : symmedianPoint A B C ∈ line[ℝ, B, orthicMidpointB A B C] := by
    rw [line_orthicMidpointB_eq_symmedianLineB h hsB, symmedianLineB_def]
    exact right_mem_affineSpan_pair ℝ B _
  have hKC : symmedianPoint A B C ∈ line[ℝ, C, orthicMidpointC A B C] := by
    rw [line_orthicMidpointC_eq_symmedianLineC h hsC, symmedianLineC_def]
    exact right_mem_affineSpan_pair ℝ C _
  exact (huniq O ⟨hOA, hOB, hOC⟩).trans (huniq (symmedianPoint A B C) ⟨hKA, hKB, hKC⟩).symm

/-- **Theorem 1 (`\label{thm:ortic}`, `main.tex:165-168, 251-256`)**: The orthic conic of a
non-right triangle $(A, B, C)$ is centered at the Lemoine point `symmedianPoint A B C`, and no
other affine point is a center of the orthic conic. -/
theorem thm_ortic {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    IsConicCenter (orthicConicProjMatrix h) (symmedianPoint A B C) ∧
      ∀ O : EuclideanSpace ℝ (Fin 2),
        IsConicCenter (orthicConicProjMatrix h) O → O = symmedianPoint A B C :=
  ⟨isConicCenter_orthicConicProjMatrix h hnr, fun _ hO ↦ thm_ortic_synthetic_unique h hnr hO⟩

/-- Radius $a b c / (a^2 + b^2 + c^2)$ of Lemoine's second circle. -/
noncomputable def lemoineSecondCircleRadius {V P : Type*} [NormedAddCommGroup V]
    [MetricSpace P] [NormedAddTorsor V P] (A B C : P) : ℝ :=
  ‖B -ᵥ C‖ * ‖C -ᵥ A‖ * ‖A -ᵥ B‖ / (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2)

/-- Definitional unfolding of `lemoineSecondCircleRadius`. -/
theorem lemoineSecondCircleRadius_def {V P : Type*} [NormedAddCommGroup V]
    [MetricSpace P] [NormedAddTorsor V P] (A B C : P) :
    lemoineSecondCircleRadius A B C =
      ‖B -ᵥ C‖ * ‖C -ᵥ A‖ * ‖A -ᵥ B‖ / (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2) := by rfl

/-- Homogeneous projective line of side $A_1 A_2$ of the Lemoine hexagon (lying on $BC$). -/
noncomputable def lemoineHexSideBCProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : Fin 3 → ℝ :=
  baryLineToProj h 1 0 0

/-- Homogeneous projective line of side $B_1 B_2$ of the Lemoine hexagon (lying on $CA$). -/
noncomputable def lemoineHexSideCAProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : Fin 3 → ℝ :=
  baryLineToProj h 0 1 0

/-- Homogeneous projective line of side $C_1 C_2$ of the Lemoine hexagon (lying on $AB$). -/
noncomputable def lemoineHexSideABProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : Fin 3 → ℝ :=
  baryLineToProj h 0 0 1

/-- Homogeneous projective line of side $B_2 C_1$ of the Lemoine hexagon (opposite to $A_1 A_2$). -/
noncomputable def lemoineHexOppBCProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : Fin 3 → ℝ :=
  baryLineToProj h (-innerFactorA A B C) (‖B -ᵥ C‖ ^ 2) (‖B -ᵥ C‖ ^ 2)

/-- Homogeneous projective line of side $C_2 A_2$ of the Lemoine hexagon (opposite to $B_1 B_2$). -/
noncomputable def lemoineHexOppCAProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : Fin 3 → ℝ :=
  baryLineToProj h (‖C -ᵥ A‖ ^ 2) (-innerFactorB A B C) (‖C -ᵥ A‖ ^ 2)

/-- Homogeneous projective line of side $A_1 B_1$ of the Lemoine hexagon (opposite to $C_1 C_2$). -/
noncomputable def lemoineHexOppABProj {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) : Fin 3 → ℝ :=
  baryLineToProj h (‖A -ᵥ B‖ ^ 2) (‖A -ᵥ B‖ ^ 2) (-innerFactorC A B C)

private theorem inscribedConicProjMatrix_isTangentToConic_baryLine
    {A B C : EuclideanSpace ℝ (Fin 2)} (h : AffineIndependent ℝ ![A, B, C]) {p q r u v w : ℝ}
    (htan : p * q * u * v + p * r * u * w + q * r * v * w = 0) :
    IsTangentToConic (inscribedConicProjMatrix h p q r) (baryLineToProj h u v w) := by
  let T := baryBasisMatrix h
  have hTinv_det : T⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (baryBasisMatrix_det_ne_zero h)
  rw [baryLineToProj_def, inscribedConicProjMatrix_def,
    isTangentToConic_mulVec_transpose hTinv_det, isTangentToConic_iff]
  have hadj : (inscribedConicBaryMatrix p q r).adjugate.mulVec ![u, v, w] =
      (2 * p ^ 2 * q ^ 2 * r ^ 2) • ![p * q * v + p * r * w, p * q * u + q * r * w,
        p * r * u + q * r * v] := by
    ext i; fin_cases i <;>
      simp [inscribedConicBaryMatrix_def, adjugate_fin_three, mulVec, dotProduct,
        Fin.sum_univ_three] <;> ring
  rw [hadj, dotProduct_smul, smul_eq_mul]
  have hdot : dotProduct ![u, v, w]
      ![p * q * v + p * r * w, p * q * u + q * r * w, p * r * u + q * r * v] =
      2 * (p * q * u * v + p * r * u * w + q * r * v * w) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [hdot, htan, mul_zero, mul_zero]

private theorem baryLine_incident_baryPoint {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) {lu lv lw x y z : ℝ}
    (hsum : x + y + z ≠ 0) (heq : lu * x + lv * y + lw * z = 0) :
    dotProduct (baryLineToProj h lu lv lw) (affineToProj (baryPoint A B C x y z)) = 0 := by
  have hpt : affineToProj (baryPoint A B C x y z) = (x + y + z)⁻¹ • baryToProj h x y z := by
    rw [baryToProj_eq_smul_affineToProj h hsum, smul_smul, inv_mul_cancel₀ hsum, one_smul]
  rw [hpt, dotProduct_smul, smul_eq_mul, dotProduct_baryLineToProj_baryToProj, heq, mul_zero]

private theorem dist_lemoineHexA₁_symmedianPoint {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    dist (lemoineHexA₁ A B C) (symmedianPoint A B C) = lemoineSecondCircleRadius A B C := by
  have hBC := innerFactorB_add_innerFactorC A B C
  have hCA := innerFactorC_add_innerFactorA A B C
  have hAB := innerFactorA_add_innerFactorB A B C
  have ha2 : 0 < ‖B -ᵥ C‖ ^ 2 := dist_eq_norm_vsub V B C ▸ dist_sq_BC_pos h
  have hb2 : 0 < ‖C -ᵥ A‖ ^ 2 := dist_eq_norm_vsub V C A ▸ dist_sq_CA_pos h
  have hc2 : 0 < ‖A -ᵥ B‖ ^ 2 := dist_eq_norm_vsub V A B ▸ dist_sq_AB_pos h
  set σ := ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2
  have hσ : 0 < σ := by linarith
  have hσne : σ ≠ 0 := hσ.ne'
  have hsum1 : (0 : ℝ) + 2 * ‖C -ᵥ A‖ ^ 2 / σ + 2 * innerFactorB A B C / σ = 1 := by
    field_simp [hσne]; dsimp [σ]; linarith
  have hsum2 : ‖B -ᵥ C‖ ^ 2 / σ + ‖C -ᵥ A‖ ^ 2 / σ + ‖A -ᵥ B‖ ^ 2 / σ = 1 := by
    field_simp [hσne]; rfl
  have hA₁ : lemoineHexA₁ A B C =
      baryPoint A B C 0 (2 * ‖C -ᵥ A‖ ^ 2 / σ) (2 * innerFactorB A B C / σ) := by
    rw [lemoineHexA₁_def, ← baryPoint_smul A B C (div_ne_zero two_ne_zero hσne)]
    congr 1 <;> ring
  have hK : symmedianPoint A B C =
      baryPoint A B C (‖B -ᵥ C‖ ^ 2 / σ) (‖C -ᵥ A‖ ^ 2 / σ) (‖A -ᵥ B‖ ^ 2 / σ) := by
    rw [symmedianPoint_def, ← baryPoint_smul A B C (inv_ne_zero hσne)]
    congr 1 <;> ring
  have hsq : dist (lemoineHexA₁ A B C) (symmedianPoint A B C) ^ 2 =
      lemoineSecondCircleRadius A B C ^ 2 := by
    rw [hA₁, hK, dist_baryPoint_sq_of_sum_eq_one A B C hsum1 hsum2,
      lemoineSecondCircleRadius_def, dist_eq_norm_vsub V B C, dist_eq_norm_vsub V C A,
      dist_eq_norm_vsub V A B]
    field_simp [hσne]
    ring
  have hr_nonneg : 0 ≤ lemoineSecondCircleRadius A B C :=
    div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)) hσ.le
  exact (sq_eq_sq₀ dist_nonneg hr_nonneg).mp hsq

private theorem dist_lemoineHexB₂_symmedianPoint {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    dist (lemoineHexB₂ A B C) (symmedianPoint A B C) = lemoineSecondCircleRadius A B C := by
  have hd : dist (lemoineHexB₂ A B C) (symmedianPoint A B C) =
      dist (lemoineHexA₁ A B C) (symmedianPoint A B C) := by
    rw [← midpoint_lemoineHexA₁_B₂ A B C h, dist_comm, dist_midpoint_right]
    symm
    rw [dist_comm, dist_midpoint_left]
  exact hd.trans (dist_lemoineHexA₁_symmedianPoint A B C h)

private theorem affineIndependent_cycle' {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    AffineIndependent ℝ ![B, C, A] := by
  let σ : Fin 3 ≃ Fin 3 :=
    ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hc : ![A, B, C] ∘ σ = ![B, C, A] := by ext i; fin_cases i <;> rfl
  exact hc ▸ h.comp_embedding σ.toEmbedding

private theorem lemoineHexA₁_cycle {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (A B C : P) :
    lemoineHexA₁ B C A = lemoineHexB₁ A B C := by
  rw [lemoineHexA₁_def, lemoineHexB₁_def, ← baryPoint_cycle A B C, innerFactorB_apply,
    innerFactorC_apply]

private theorem lemoineHexB₁_cycle {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (A B C : P) :
    lemoineHexB₁ B C A = lemoineHexC₁ A B C := by
  rw [lemoineHexB₁_def, lemoineHexC₁_def, ← baryPoint_cycle A B C, innerFactorC_apply,
    innerFactorA_apply]

private theorem symmedianPoint_cycle' {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P] (A B C : P) :
    symmedianPoint B C A = symmedianPoint A B C := by
  rw [symmedianPoint_def, symmedianPoint_def, ← baryPoint_cycle A B C]

private theorem lemoineSecondCircleRadius_cycle {V P : Type*} [NormedAddCommGroup V]
    [MetricSpace P] [NormedAddTorsor V P] (A B C : P) :
    lemoineSecondCircleRadius B C A = lemoineSecondCircleRadius A B C := by
  simp only [lemoineSecondCircleRadius_def]; ring

private theorem dist_lemoineHexB₁_symmedianPoint {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    dist (lemoineHexB₁ A B C) (symmedianPoint A B C) = lemoineSecondCircleRadius A B C := by
  rw [← lemoineHexA₁_cycle, ← symmedianPoint_cycle', ← lemoineSecondCircleRadius_cycle]
  exact dist_lemoineHexA₁_symmedianPoint B C A (affineIndependent_cycle' h)

private theorem dist_lemoineHexC₂_symmedianPoint {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    dist (lemoineHexC₂ A B C) (symmedianPoint A B C) = lemoineSecondCircleRadius A B C := by
  have hd : dist (lemoineHexC₂ A B C) (symmedianPoint A B C) =
      dist (lemoineHexB₁ A B C) (symmedianPoint A B C) := by
    rw [← midpoint_lemoineHexB₁_C₂ A B C h, dist_comm, dist_midpoint_right]
    symm
    rw [dist_comm, dist_midpoint_left]
  exact hd.trans (dist_lemoineHexB₁_symmedianPoint A B C h)

private theorem dist_lemoineHexC₁_symmedianPoint {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    dist (lemoineHexC₁ A B C) (symmedianPoint A B C) = lemoineSecondCircleRadius A B C := by
  rw [← lemoineHexB₁_cycle, ← symmedianPoint_cycle', ← lemoineSecondCircleRadius_cycle]
  exact dist_lemoineHexB₁_symmedianPoint B C A (affineIndependent_cycle' h)

private theorem dist_lemoineHexA₂_symmedianPoint {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (A B C : P) (h : AffineIndependent ℝ ![A, B, C]) :
    dist (lemoineHexA₂ A B C) (symmedianPoint A B C) = lemoineSecondCircleRadius A B C := by
  have hd : dist (lemoineHexA₂ A B C) (symmedianPoint A B C) =
      dist (lemoineHexC₁ A B C) (symmedianPoint A B C) := by
    rw [← midpoint_lemoineHexA₂_C₁ A B C h, dist_comm, dist_midpoint_left]
    symm
    rw [dist_comm, dist_midpoint_right]
  exact hd.trans (dist_lemoineHexC₁_symmedianPoint A B C h)

private theorem opp_vsub_eq_of_midpoint_eq {V P : Type*} [AddCommGroup V] [Module ℝ V]
    [AddTorsor V P] {X₁ X₂ Y₁ Y₂ K : P}
    (h₁ : midpoint ℝ X₁ Y₂ = K) (h₂ : midpoint ℝ X₂ Y₁ = K) :
    X₂ -ᵥ X₁ = Y₂ -ᵥ Y₁ := by
  have e1 := congrArg (· -ᵥ X₁) h₁
  have e2 := congrArg (· -ᵥ X₂) h₂
  simp only [midpoint, AffineMap.lineMap_apply, vadd_vsub] at e1 e2
  have e3 : Y₂ -ᵥ X₁ = (2 : ℝ) • (K -ᵥ X₁) := by rw [← e1, smul_smul]; norm_num
  have e4 : Y₁ -ᵥ X₂ = (2 : ℝ) • (K -ᵥ X₂) := by rw [← e2, smul_smul]; norm_num
  have e5 : (Y₂ -ᵥ X₁) - (Y₁ -ᵥ X₂) = (2 : ℝ) • (X₂ -ᵥ X₁) := by
    rw [e3, e4, ← smul_sub, vsub_sub_vsub_cancel_left]
  calc X₂ -ᵥ X₁ = ((2 : ℝ) • (X₂ -ᵥ X₁)) - (X₂ -ᵥ X₁) := by module
    _ = ((Y₂ -ᵥ X₁) - (Y₁ -ᵥ X₂)) - (X₂ -ᵥ X₁) := by rw [← e5]
    _ = (Y₂ -ᵥ X₁) - ((Y₁ -ᵥ X₂) + (X₂ -ᵥ X₁)) := by abel
    _ = (Y₂ -ᵥ X₁) - (Y₁ -ᵥ X₁) := by rw [vsub_add_vsub_cancel]
    _ = Y₂ -ᵥ Y₁ := vsub_sub_vsub_cancel_right Y₂ Y₁ X₁

/-- Opposite sides of the Lemoine hexagon $[A_1 A_2 C_1 C_2 B_1 B_2]$ are parallel and congruent
(`main.tex:331`). -/
theorem lemma_ortic_hexagon_opp_sides {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) :
    (lemoineHexA₂ A B C -ᵥ lemoineHexA₁ A B C = lemoineHexB₂ A B C -ᵥ lemoineHexC₁ A B C ∧
      ‖lemoineHexA₂ A B C -ᵥ lemoineHexA₁ A B C‖ = ‖lemoineHexB₂ A B C -ᵥ lemoineHexC₁ A B C‖) ∧
     (lemoineHexB₂ A B C -ᵥ lemoineHexB₁ A B C = lemoineHexC₂ A B C -ᵥ lemoineHexA₁ A B C ∧
      ‖lemoineHexB₂ A B C -ᵥ lemoineHexB₁ A B C‖ = ‖lemoineHexC₂ A B C -ᵥ lemoineHexA₁ A B C‖) ∧
     (lemoineHexC₂ A B C -ᵥ lemoineHexC₁ A B C = lemoineHexA₂ A B C -ᵥ lemoineHexB₁ A B C ∧
      ‖lemoineHexC₂ A B C -ᵥ lemoineHexC₁ A B C‖ = ‖lemoineHexA₂ A B C -ᵥ lemoineHexB₁ A B C‖) := by
  have hmB₂A₁ : midpoint ℝ (lemoineHexB₂ A B C) (lemoineHexA₁ A B C) = symmedianPoint A B C := by
    rw [midpoint_comm]; exact midpoint_lemoineHexA₁_B₂ A B C h
  have hmC₁A₂ : midpoint ℝ (lemoineHexC₁ A B C) (lemoineHexA₂ A B C) = symmedianPoint A B C := by
    rw [midpoint_comm]; exact midpoint_lemoineHexA₂_C₁ A B C h
  have hmC₂B₁ : midpoint ℝ (lemoineHexC₂ A B C) (lemoineHexB₁ A B C) = symmedianPoint A B C := by
    rw [midpoint_comm]; exact midpoint_lemoineHexB₁_C₂ A B C h
  have hopp1 : lemoineHexA₂ A B C -ᵥ lemoineHexA₁ A B C =
      lemoineHexB₂ A B C -ᵥ lemoineHexC₁ A B C :=
    opp_vsub_eq_of_midpoint_eq (midpoint_lemoineHexA₁_B₂ A B C h) (midpoint_lemoineHexA₂_C₁ A B C h)
  have hopp2 : lemoineHexB₂ A B C -ᵥ lemoineHexB₁ A B C =
      lemoineHexC₂ A B C -ᵥ lemoineHexA₁ A B C :=
    opp_vsub_eq_of_midpoint_eq (midpoint_lemoineHexB₁_C₂ A B C h) hmB₂A₁
  have hopp3 : lemoineHexC₂ A B C -ᵥ lemoineHexC₁ A B C =
      lemoineHexA₂ A B C -ᵥ lemoineHexB₁ A B C :=
    opp_vsub_eq_of_midpoint_eq hmC₁A₂ hmC₂B₁
  exact ⟨⟨hopp1, congrArg norm hopp1⟩, ⟨hopp2, congrArg norm hopp2⟩, ⟨hopp3, congrArg norm hopp3⟩⟩

/-- **Lemma 4 (`\label{lemma:ortic_hexagon}`, `main.tex:323-333, 349-350`)**: The Lemoine hexagon
$[A_1 A_2 C_1 C_2 B_1 B_2]$ is inscribed in Lemoine's second circle centered at
`symmedianPoint A B C` of radius `lemoineSecondCircleRadius A B C` and circumscribes the orthic
conic (touching `BC, CA, AB` at the altitude feet $A_h, B_h, C_h$ and touching the opposite sides
`B₂C₁, C₂A₁, A₂B₁`). -/
theorem lemma_ortic_hexagon {A B C : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![A, B, C]) (hnr : IsNonRightTriangle A B C) :
    (lemoineHexA₁ A B C ∈ Metric.sphere (symmedianPoint A B C) (lemoineSecondCircleRadius A B C) ∧
     lemoineHexA₂ A B C ∈ Metric.sphere (symmedianPoint A B C) (lemoineSecondCircleRadius A B C) ∧
     lemoineHexB₁ A B C ∈ Metric.sphere (symmedianPoint A B C) (lemoineSecondCircleRadius A B C) ∧
     lemoineHexB₂ A B C ∈ Metric.sphere (symmedianPoint A B C) (lemoineSecondCircleRadius A B C) ∧
     lemoineHexC₁ A B C ∈ Metric.sphere (symmedianPoint A B C) (lemoineSecondCircleRadius A B C) ∧
     lemoineHexC₂ A B C ∈ Metric.sphere (symmedianPoint A B C) (lemoineSecondCircleRadius A B C)) ∧
    (IsTangentToConic (orthicConicProjMatrix h) (lemoineHexSideBCProj h) ∧
     IsTangentToConic (orthicConicProjMatrix h) (lemoineHexSideCAProj h) ∧
     IsTangentToConic (orthicConicProjMatrix h) (lemoineHexSideABProj h) ∧
     IsTangentToConic (orthicConicProjMatrix h) (lemoineHexOppBCProj h) ∧
     IsTangentToConic (orthicConicProjMatrix h) (lemoineHexOppCAProj h) ∧
     IsTangentToConic (orthicConicProjMatrix h) (lemoineHexOppABProj h)) ∧
    (dotProduct (lemoineHexOppBCProj h) (affineToProj (lemoineHexB₂ A B C)) = 0 ∧
     dotProduct (lemoineHexOppBCProj h) (affineToProj (lemoineHexC₁ A B C)) = 0 ∧
     dotProduct (lemoineHexOppCAProj h) (affineToProj (lemoineHexC₂ A B C)) = 0 ∧
     dotProduct (lemoineHexOppCAProj h) (affineToProj (lemoineHexA₁ A B C)) = 0 ∧
     dotProduct (lemoineHexOppABProj h) (affineToProj (lemoineHexA₂ A B C)) = 0 ∧
     dotProduct (lemoineHexOppABProj h) (affineToProj (lemoineHexB₁ A B C)) = 0) := by
  obtain ⟨_, _, _⟩ := isNonRightTriangle_iff.mp hnr
  obtain ⟨htBC, htCA, htAB, _, _, _⟩ := orthicConicProjMatrix_tangent_sides h hnr
  have hBC := innerFactorB_add_innerFactorC A B C
  have hCA := innerFactorC_add_innerFactorA A B C
  have hAB := innerFactorA_add_innerFactorB A B C
  have ha2 : 0 < ‖B -ᵥ C‖ ^ 2 := dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) B C ▸
    dist_sq_BC_pos h
  have hb2 : 0 < ‖C -ᵥ A‖ ^ 2 := dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) C A ▸
    dist_sq_CA_pos h
  have hc2 : 0 < ‖A -ᵥ B‖ ^ 2 := dist_eq_norm_vsub (EuclideanSpace ℝ (Fin 2)) A B ▸
    dist_sq_AB_pos h
  have hσ : 0 < ‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2 := by linarith
  have hhalf : innerFactorA A B C + innerFactorB A B C + innerFactorC A B C =
      (‖B -ᵥ C‖ ^ 2 + ‖C -ᵥ A‖ ^ 2 + ‖A -ᵥ B‖ ^ 2) / 2 := by linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨htBC, htCA, htAB, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact dist_lemoineHexA₁_symmedianPoint A B C h
  · exact dist_lemoineHexA₂_symmedianPoint A B C h
  · exact dist_lemoineHexB₁_symmedianPoint A B C h
  · exact dist_lemoineHexB₂_symmedianPoint A B C h
  · exact dist_lemoineHexC₁_symmedianPoint A B C h
  · exact dist_lemoineHexC₂_symmedianPoint A B C h
  · rw [lemoineHexOppBCProj, orthicConicProjMatrix_def]
    refine inscribedConicProjMatrix_isTangentToConic_baryLine h ?_
    linear_combination -innerFactorA A B C ^ 2 * innerFactorB A B C * innerFactorC A B C *
      ‖B -ᵥ C‖ ^ 2 * hBC
  · rw [lemoineHexOppCAProj, orthicConicProjMatrix_def]
    refine inscribedConicProjMatrix_isTangentToConic_baryLine h ?_
    linear_combination -innerFactorA A B C * innerFactorB A B C ^ 2 * innerFactorC A B C *
      ‖C -ᵥ A‖ ^ 2 * hCA
  · rw [lemoineHexOppABProj, orthicConicProjMatrix_def]
    refine inscribedConicProjMatrix_isTangentToConic_baryLine h ?_
    linear_combination -innerFactorA A B C * innerFactorB A B C * innerFactorC A B C ^ 2 *
      ‖A -ᵥ B‖ ^ 2 * hAB
  · rw [lemoineHexOppBCProj, lemoineHexB₂_def]
    exact baryLine_incident_baryPoint h (by linarith) (by ring)
  · rw [lemoineHexOppBCProj, lemoineHexC₁_def]
    exact baryLine_incident_baryPoint h (by linarith) (by ring)
  · rw [lemoineHexOppCAProj, lemoineHexC₂_def]
    exact baryLine_incident_baryPoint h (by linarith) (by ring)
  · rw [lemoineHexOppCAProj, lemoineHexA₁_def]
    exact baryLine_incident_baryPoint h (by linarith) (by ring)
  · rw [lemoineHexOppABProj, lemoineHexA₂_def]
    exact baryLine_incident_baryPoint h (by linarith) (by ring)
  · rw [lemoineHexOppABProj, lemoineHexB₁_def]
    exact baryLine_incident_baryPoint h (by linarith) (by ring)

end OrthicConicAndLemoineHexagon

end Papers.arxiv_2201_05631
