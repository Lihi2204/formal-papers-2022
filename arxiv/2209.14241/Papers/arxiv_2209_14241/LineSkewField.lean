module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Cross Ratio
   Geometry Advances for Four Co-Linear Points in the Desargues Affine Plane-Skew Field",
   arXiv:2209.14241 (v1), https://arxiv.org/abs/2209.14241, DOI:
   https://doi.org/10.5269/bspm.75627. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2209_14241.DesarguesPlane

/-!
# Skew-Field and Field Coordinatization of a Line in Desarguesian and Pappian Planes

Proves the skew-field and field axioms for synthetic geometric addition and multiplication on any
line `LinePoint P l` in a Desarguesian or Pappian Desarguesian affine plane, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2209.14241».lineAdd`, `Papers.«arxiv-2209.14241».lineNeg`,
  `Papers.«arxiv-2209.14241».lineMul`, `Papers.«arxiv-2209.14241».lineInv`: canonical synthetic
  addition, negation, multiplication, and inversion on `LinePoint P l`.
- `Papers.«arxiv-2209.14241».lineAdd_assoc`, `Papers.«arxiv-2209.14241».lineAdd_comm`,
  `Papers.«arxiv-2209.14241».lineMul_assoc`, `Papers.«arxiv-2209.14241».lineMul_left_distrib`,
  `Papers.«arxiv-2209.14241».lineMul_right_distrib`, `Papers.«arxiv-2209.14241».lineMul_comm`:
  skew-field and field laws derived from Desargues' and Pappus's axioms.
- `Papers.«arxiv-2209.14241».divisionRingOfLine`, `Papers.«arxiv-2209.14241».fieldOfLine`,
  `Papers.«arxiv-2209.14241».instDivisionRingLinePoint`,
  `Papers.«arxiv-2209.14241».instFieldLinePoint`: `DivisionRing` and `Field` structures on
  `LinePoint P l` and `LinePoint P (lineOI L hOI)`.

## Source correspondence

Compiled source `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`
(`arXiv:2209.14241v1`), Section 1.2 (`lines 184–220`): skew-field structure on
$(\ell^{OI}, +, \cdot)$ in a Desargues affine plane and commutative field structure in a Pappian
Desarguesian affine plane.
-/

@[expose] public section

namespace Papers.arxiv_2209_14241

open _root_.Configuration PartialLinear AffinePlane

local notation "jL" => joinLine
local notation "pL" => parallelLine
local notation "ljL" => left_mem_joinLine
local notation "rjL" => right_mem_joinLine
local notation "mpL" => mem_parallelLine
local notation "ppL" => parallel_parallelLine
local notation "eqPt" => eq_of_ne_line
local notation "eqLn" => eq_of_ne_point
local notation "ejL" => eq_joinLine_of_mem
local notation "epL" => eq_parallelLine_of_mem_parallel
local notation "jLs" => joinLine_symm
local notation "lnNe" => line_ne_of_point_not_mem
local notation "npP" => not_parallel_of_parallel
local notation "nmP" => not_mem_of_parallel_ne
local notation "npJ" => not_parallel_joinLine_of_mem_not_mem
local notation "addP" => addAuxPoint
local notation "mulP" => mulAuxPoint
local notation "addW" => lineAddWith
local notation "mulW" => lineMulWith
local notation "addP_nm" => addAuxPoint_not_mem
local notation "addP_mp" => addAuxPoint_mem_parallel
local notation "addP_ms" => addAuxPoint_mem_side
local notation "mulP_mr" => mulAuxPoint_mem_ray
local notation "mulP_nm" => mulAuxPoint_not_mem_of_ne_origin
local notation "mulP_ms" => mulAuxPoint_mem_side
local notation "mulP_O" => mulAuxPoint_eq_origin_iff
local notation "pAddW" => parallel_lineAddWith
local notation "eqAddW" => eq_lineAddWith_iff
local notation "eqMulW" => eq_lineMulWith_iff

section LineSkewField
variable {P L : Type*} [Membership P L] [AffinePlane P L]
section
/-- Canonical geometric addition on `LinePoint P l` with origin `O`. -/
noncomputable def lineAdd {l : L} (O A B : LinePoint P l) : LinePoint P l :=
  lineAddWith O (auxPoint l).2 A B
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma zero_lineAdd {l : L} (O B : LinePoint P l) : lineAdd O O B = B := zero_lineAddWith O _ B
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineAdd_zero {l : L} (O A : LinePoint P l) : lineAdd O A O = A := lineAddWith_zero O _ A
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma not_parallel_neg_step3 {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A : LinePoint P l) :
    ¬ Parallel P (pL P (jL L (ne_of_mem_not_mem O.2 (addP_nm O hB₁ A))) B₁) l :=
  npP (npJ O.2 (addP_nm O hB₁ A) _) (ppL P _ B₁) (Parallel.refl l)
/-- Geometric additive inverse `-A` relative to origin `O` and auxiliary point `B₁ ∉ l`. -/
noncomputable def lineNegWith {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A : LinePoint P l) : LinePoint P l :=
  ⟨interPoint (not_parallel_neg_step3 O hB₁ A), interPoint_mem_right _⟩
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineAddWith_lineNegWith {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A : LinePoint P l) : lineAddWith O hB₁ A (lineNegWith O hB₁ A) = O := by
  symm; rw [eqAddW]; exact mPJ (nmem O.2 (addP_nm O hB₁ A)) (pJ (nmem (lineNegWith O hB₁ A).2 hB₁)
      (interPoint_mem_left (not_parallel_neg_step3 O hB₁ A))).symm
/-- Canonical geometric additive inverse on `LinePoint P l` with origin `O`. -/
noncomputable def lineNeg {l : L} (O A : LinePoint P l) : LinePoint P l :=
  lineNegWith O (auxPoint l).2 A
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineAdd_neg_cancel {l : L} (O A : LinePoint P l) : lineAdd O A (lineNeg O A) = O :=
  lineAddWith_lineNegWith O (auxPoint l).2 A
/-- Canonical geometric multiplication on `LinePoint P l` with origin `O` and unit `I`. -/
noncomputable def lineMul {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    (A B : LinePoint P l) : LinePoint P l := lineMulWith O I hOI (auxPoint l).2 A B
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma zero_lineMul {l : L} (O I : LinePoint P l) (hOI : O ≠ I) (B : LinePoint P l) :
    lineMul O I hOI O B = O := zero_lineMulWith O I hOI _ B
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineMul_zero {l : L} (O I : LinePoint P l) (hOI : O ≠ I) (A : LinePoint P l) :
    lineMul O I hOI A O = O := lineMulWith_zero O I hOI _ A
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma one_lineMul {l : L} (O I : LinePoint P l) (hOI : O ≠ I) (B : LinePoint P l) :
    lineMul O I hOI I B = B := one_lineMulWith O I hOI _ B
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineMul_one {l : L} (O I : LinePoint P l) (hOI : O ≠ I) (A : LinePoint P l) :
    lineMul O I hOI A I = A := lineMulWith_one O I hOI _ A
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma not_parallel_inv_step3 {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) {A : LinePoint P l} (hAO : A ≠ O) :
    ¬ Parallel P (pL P (jL L (ne_of_mem_not_mem I.2 (mulP_nm O I hOI hB₁ hAO))) B₁) l :=
  npP (npJ I.2 (mulP_nm O I hOI hB₁ hAO) _) (ppL P _ B₁) (Parallel.refl l)
/-- Geometric multiplicative inverse `A⁻¹` for `A ≠ O`. -/
noncomputable def lineInvWith {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) {A : LinePoint P l} (hAO : A ≠ O) : LinePoint P l :=
  ⟨interPoint (not_parallel_inv_step3 O I hOI hB₁ hAO), interPoint_mem_right _⟩
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineMulWith_lineInvWith {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) {A : LinePoint P l} (hAO : A ≠ O) :
    lineMulWith O I hOI hB₁ A (lineInvWith O I hOI hB₁ hAO) = I := by
  symm; rw [eqMulW]; exact mPJ (nmem I.2 (mulP_nm O I hOI hB₁ hAO))
    (pJ (nmem (lineInvWith O I hOI hB₁ hAO).2 hB₁)
      (interPoint_mem_left (not_parallel_inv_step3 O I hOI hB₁ hAO))).symm
/-- Canonical geometric multiplicative inverse on `LinePoint P l` (`O⁻¹ = O`). -/
noncomputable def lineInv {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    (A : LinePoint P l) : LinePoint P l :=
  @dite _ (A = O) (Classical.propDecidable _) (fun _ => O)
    (fun hAO => lineInvWith O I hOI (auxPoint l).2 hAO)
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineInv_zero {l : L} (O I : LinePoint P l) (hOI : O ≠ I) :
    lineInv O I hOI O = O := by simp [lineInv]
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineMul_inv_cancel {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {A : LinePoint P l} (hAO : A ≠ O) : lineMul O I hOI A (lineInv O I hOI A) = I := by
  dsimp only [lineInv]; split_ifs; { contradiction }
  exact lineMulWith_lineInvWith O I hOI (auxPoint l).2 hAO
/-- Distinctness of join lines from distinct points of `l` to off-line points. -/
lemma jNeL {l : L} {X Y : LinePoint P l} {R S : P} (hR : R ∉ l) (hS : S ∉ l) (hXY : X ≠ Y) :
    jL L (nmem X.2 hR) ≠ jL L (nmem Y.2 hS) :=
  fun e => hXY (Subtype.ext (eqPt (jNe (nmem X.2 hR) hR).symm X.2 Y.2 (ljL L _) (e ▸ ljL L _)))
end
variable [IsDesarguesianAffinePlane P L]
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineAdd_eq_lineAddWith {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A B : LinePoint P l) : lineAdd O A B = lineAddWith O hB₁ A B :=
  lineAddWith_aux_indep O (auxPoint l).2 hB₁ A B
local notation "addEq" => lineAdd_eq_lineAddWith
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma lineMul_eq_lineMulWith {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A B : LinePoint P l) :
    lineMul O I hOI A B = lineMulWith O I hOI hB₁ A B :=
  lineMulWith_aux_indep O I hOI (auxPoint l).2 hB₁ A B
local notation "mulEq" => lineMul_eq_lineMulWith
/-- Associativity of geometric addition `(A + B) + C = A + (B + C)` in a Desarguesian affine
plane. -/
theorem lineAdd_assoc {l : L} (O A B C : LinePoint P l) :
    lineAdd O (lineAdd O A B) C = lineAdd O A (lineAdd O B C) := by
  by_cases hAO : A = O; { rw [hAO, zero_lineAdd, zero_lineAdd] }
  by_cases hBO : B = O; { rw [hBO, lineAdd_zero, zero_lineAdd] }
  by_cases hCO : C = O; { rw [hCO, lineAdd_zero, lineAdd_zero] }
  by_cases hex3 : ∃ Q : P, Q ∈ l ∧ Q ≠ O.1 ∧ Q ≠ A.1
  · obtain ⟨Q, hQl, hQO, hQA⟩ := hex3; obtain ⟨B₁, B₁', hB₁, hB₁', hpar_ne⟩ :=
      exists_two_parallels_of_third_point O A.2 (coe_ne hAO) hQl hQO hQA
    rw [addEq O hB₁ A B, addEq O hB₁ _ C, addEq O hB₁ B C, addEq O hB₁' A _]
    let AB := addW O hB₁ A B; let BC := addW O hB₁ B C; let ABC := addW O hB₁ AB C
    let Q₁ := addP O hB₁ B; let S := addP O hB₁ AB
    have hBQ₁ := nmem B.2 (addP_nm O hB₁ B); have hABS := nmem AB.2 (addP_nm O hB₁ AB)
    have hBCQ₁ := nmem BC.2 (addP_nm O hB₁ B); have hABCS := nmem ABC.2 (addP_nm O hB₁ AB)
    have hB_AB := aNR O hB₁ hAO B; have hQ₁S : Q₁ ≠ S := fun e => hB_AB (aInj O hB₁ e)
    have hpar_BC := (pAddW O hB₁ B C).trans (pAddW O hB₁ AB C).symm
    have hBC_ABC : BC ≠ ABC := fun e => hQ₁S (eqPt (neJP BC.2 (addP_nm O hB₁ B) hBCQ₁ B₁)
      (rjL L hBCQ₁) (hpar_BC.symm.eq_of_mem (e ▸ ljL L hABCS) (ljL L hBCQ₁) ▸ rjL L hABCS)
      (addP_mp O hB₁ B) (addP_mp O hB₁ AB))
    rw [eqAddW]; exact mPJ (nmem ABC.2 (addP_nm O hB₁' A)) (dStrips (pNe hB₁).symm (pNe hB₁').symm
      hpar_ne (ppL P l B₁).symm ((ppL P l B₁).trans (ppL P l B₁').symm) (coe_ne hBC_ABC) hQ₁S
      BC.2 ABC.2 (addP_mp O hB₁ B) (addP_mp O hB₁ AB) (mpL P l B₁') (addP_mp O hB₁' A) hpar_BC
      (dStrips (pNe hB₁) hpar_ne (pNe hB₁').symm (ppL P l B₁) (ppL P l B₁').symm
        hQ₁S (coe_ne hB_AB) (addP_mp O hB₁ B) (addP_mp O hB₁ AB) B.2 AB.2 (mpL P l B₁')
        (addP_mp O hB₁' A) (pJsym hBQ₁ hABS ((pAddS O hB₁ B hBQ₁).trans (pAddS O hB₁ AB hABS).symm))
        (aTrP O hB₁ hB₁' hpar_ne hAO B))).symm
  · push Not at hex3; rw [Subtype.ext (hex3 B.1 B.2 (coe_ne hBO)),
      Subtype.ext (hex3 C.1 C.2 (coe_ne hCO)), addEq O (auxPoint l).2 A A, aTwo O A (auxPoint l).2
      (fun X hXl => by_cases (fun h : X = O.1 => Or.inl h) (fun h => Or.inr (hex3 X hXl h))),
      zero_lineAdd, lineAdd_zero]
/-- Associativity of geometric multiplication `(A * B) * C = A * (B * C)` in a Desarguesian
affine plane. -/
theorem lineMul_assoc {l : L} (O I : LinePoint P l) (hOI : O ≠ I) (A B C : LinePoint P l) :
    lineMul O I hOI (lineMul O I hOI A B) C = lineMul O I hOI A (lineMul O I hOI B C) := by
  by_cases hAO : A = O; { rw [hAO, zero_lineMul, zero_lineMul, zero_lineMul] }
  by_cases hBO : B = O; { rw [hBO, lineMul_zero, zero_lineMul, lineMul_zero] }
  by_cases hCO : C = O; { rw [hCO, lineMul_zero, lineMul_zero, lineMul_zero] }
  by_cases hAI : A = I; { rw [hAI, one_lineMul, one_lineMul] }
  by_cases hBI : B = I; { rw [hBI, lineMul_one, one_lineMul] }
  by_cases hCI : C = I; { rw [hCI, lineMul_one, lineMul_one] }
  obtain ⟨B₁, B₁', hB₁, hB₁', hray_ne⟩ := exists_two_rays O
  rw [mulEq O I hOI hB₁ A B, mulEq O I hOI hB₁ _ C, mulEq O I hOI hB₁ B C, mulEq O I hOI hB₁' A _]
  let AB := mulW O I hOI hB₁ A B; let BC := mulW O I hOI hB₁ B C; let ABC := mulW O I hOI hB₁ AB C
  have hAB_O := mNZ O I hOI hB₁ hAO hBO; have hBC_O := mNZ O I hOI hB₁ hBO hCO
  have hABC_O := mNZ O I hOI hB₁ hAB_O hCO; let P₁' := mulP O I hOI hB₁' A
  let Q₁ := mulP O I hOI hB₁ B; let S := mulP O I hOI hB₁ AB
  have hOB₁ := nmem O.2 hB₁; have hOB₁' := nmem O.2 hB₁'
  have hP₁'_O : P₁' ≠ O.1 := mt (mulP_O O I hOI hB₁' A).mp hAO
  have hQ₁_O : Q₁ ≠ O.1 := mt (mulP_O O I hOI hB₁ B).mp hBO
  have hS_O : S ≠ O.1 := mt (mulP_O O I hOI hB₁ AB).mp hAB_O
  have hBQ₁ := nmem B.2 (mulP_nm O I hOI hB₁ hBO)
  have hABS := nmem AB.2 (mulP_nm O I hOI hB₁ hAB_O)
  have hBCQ₁ := nmem BC.2 (mulP_nm O I hOI hB₁ hBO)
  have hABCS := nmem ABC.2 (mulP_nm O I hOI hB₁ hAB_O)
  have hB_AB := mNR O I hOI hB₁ hAI hBO; have hQ₁S : Q₁ ≠ S := fun e => hB_AB (mInj O I hOI hB₁ e)
  have hpar_BC_ABC := (pMulW O I hOI hB₁ B C hBCQ₁).symm.trans (pMulW O I hOI hB₁ AB C hABCS)
  have hBC_ABC : BC ≠ ABC := fun e => hQ₁S (eqPt (fun e' => hBC_O (Subtype.ext (eqPt (rNe O hB₁)
      BC.2 O.2 (by have h := ljL L hBCQ₁; rw [e'] at h; exact h) (ljL L hOB₁)))) (rjL L hBCQ₁)
    ((hpar_BC_ABC.eq_of_mem (vmJ hBCQ₁ e) (ljL L hABCS)).symm ▸ rjL L hABCS)
    (mulP_mr O I hOI hB₁ B) (mulP_mr O I hOI hB₁ AB))
  rw [eqMulW]; exact mPJ (nmem ABC.2 (mulP_nm O I hOI hB₁' hAO)) (dRays (rNe O hB₁) (rNe O hB₁')
    hray_ne O.2 (ljL L hOB₁) (ljL L hOB₁') (coe_ne hBC_O) hQ₁_O hOB₁'.symm (coe_ne hABC_O) hS_O
    hP₁'_O (coe_ne hBC_ABC) hQ₁S BC.2 ABC.2 (mulP_mr O I hOI hB₁ B) (mulP_mr O I hOI hB₁ AB)
    (rjL L hOB₁') (mulP_mr O I hOI hB₁' A) hpar_BC_ABC
    (dRays (rNe O hB₁).symm hray_ne (rNe O hB₁') (ljL L hOB₁) O.2 (ljL L hOB₁')
      hQ₁_O (coe_ne hBO) hOB₁'.symm hS_O (coe_ne hAB_O) hP₁'_O hQ₁S (coe_ne hB_AB)
      (mulP_mr O I hOI hB₁ B) (mulP_mr O I hOI hB₁ AB) B.2 AB.2 (rjL L hOB₁')
      (mulP_mr O I hOI hB₁' A)
      (pJsym hBQ₁ hABS ((pMulS O I hOI hB₁ B hBQ₁).symm.trans (pMulS O I hOI hB₁ AB hABS)))
      (mTrR O I hOI hB₁ hB₁' hray_ne hAO hAI B))).symm
/-- Left distributivity `A * (B + C) = A * B + A * C` in a Desarguesian affine plane. -/
theorem lineMul_left_distrib {l : L} (O I : LinePoint P l) (hOI : O ≠ I) (A B C : LinePoint P l) :
    lineMul O I hOI A (lineAdd O B C) = lineAdd O (lineMul O I hOI A B) (lineMul O I hOI A C) := by
  by_cases hAO : A = O; { rw [hAO, zero_lineMul, zero_lineMul, zero_lineMul, zero_lineAdd] }
  by_cases hBO : B = O; { rw [hBO, zero_lineAdd, lineMul_zero, zero_lineAdd] }
  by_cases hCO : C = O; { rw [hCO, lineAdd_zero, lineMul_zero, lineAdd_zero] }
  by_cases hAI : A = I; { rw [hAI, one_lineMul, one_lineMul, one_lineMul] }
  obtain ⟨B₁, hB₁⟩ := exists_not_mem_line (P := P) l
  let P₁ := mulP O I hOI hB₁ A; have hP₁l := mulP_nm O I hOI hB₁ hAO
  rw [addEq O hB₁ B C, mulEq O I hOI hB₁ A _, mulEq O I hOI hB₁ A B, mulEq O I hOI hB₁ A C,
    addEq O hP₁l]
  let BC := addW O hB₁ B C; let AB := mulW O I hOI hB₁ A B
  let AC := mulW O I hOI hB₁ A C; let E := addW O hP₁l AB AC
  have hOB₁ := nmem O.2 hB₁; have hB₁P₁ := mNe O I hOI hB₁ hAI
  have hP₁O : P₁ ≠ O.1 := mt (mulP_O O I hOI hB₁ A).mp hAO
  have hm_m' : pL P l B₁ ≠ pL P l P₁ := fun e => by
    have hB₁_mem : B₁ ∈ pL P l P₁ := e ▸ mpL P l B₁
    have h_line_eq : jL L hOB₁ = pL P l P₁ :=
      eqLn hB₁P₁ (rjL L hOB₁) (mulP_mr O I hOI hB₁ A) hB₁_mem (mpL P l P₁)
    have hO_mem : O.1 ∈ pL P l P₁ := h_line_eq ▸ ljL L hOB₁
    exact hP₁l (Eq.subst (motive := fun m => P₁ ∈ m)
      ((ppL P l P₁).eq_of_mem hO_mem O.2) (mpL P l P₁))
  have hABP₁ := nmem AB.2 hP₁l; have hACP₁ := nmem AC.2 hP₁l; have hEP₁ := nmem E.2 hP₁l
  let Q₁ := addP O hB₁ B; have hQ₁l := addP_nm O hB₁ B; have hQ₁O : Q₁ ≠ O.1 := (nmem O.2 hQ₁l).symm
  have hrQl := lnNe (ljL L hQ₁O) hQ₁l; have hrQr : jL L hQ₁O ≠ jL L hOB₁ := fun e => aNe O hB₁ hBO
    (eqPt (neJP O.2 hB₁ hOB₁ B₁) (rjL L hOB₁) (e ▸ ljL L hQ₁O) (mpL P l B₁) (addP_mp O hB₁ B))
  have hnpQ := npP (npJ O.2 hQ₁l hQ₁O.symm) (pCg (jLs L hQ₁O).symm rfl (Parallel.refl _))
    (ppL P l P₁)
  let R₁' := interPoint hnpQ; have hR₁'r := interPoint_mem_left hnpQ
  have hR₁'p := interPoint_mem_right hnpQ; have hR₁'l := nmP (ppL P l P₁) (pNe hP₁l) hR₁'p
  have hR₁'O : R₁' ≠ O.1 := (nmem O.2 hR₁'l).symm; have hABR₁' := nmem AB.2 hR₁'l
  have hQ₁_R₁' : Q₁ ≠ R₁' := fun e => hm_m' ((epL P (addP_mp O hB₁ B) (ppL P l B₁)).trans
    (epL P (e ▸ hR₁'p : Q₁ ∈ pL P l P₁) (ppL P l P₁)).symm)
  have hP₁R₁' : P₁ ≠ R₁' := fun e => hrQr (eqLn hP₁O
    (Eq.subst (motive := fun x => x ∈ jL L hQ₁O) e.symm hR₁'r) (rjL L hQ₁O)
    (mulP_mr O I hOI hB₁ A) (ljL L hOB₁))
  have hpBQ : Parallel P (jL L (aNe O hB₁ hBO)) (jL L hP₁R₁') := by
    rw [← ejL L (aNe O hB₁ hBO) (mpL P l B₁) (addP_mp O hB₁ B), ← ejL L hP₁R₁' (mpL P l P₁) hR₁'p]
    exact (ppL P l B₁).trans (ppL P l P₁).symm
  have hR₁'eq : R₁' = addP O hP₁l AB := (eq_interPoint_iff (not_parallel_add_aux O hP₁l AB)).mpr
    ⟨hR₁'p, mPJ hABR₁'.symm (by
      rw [jLs L hABR₁'.symm, ← ejL L (nmem O.2 hP₁l) (ljL L hOB₁) (mulP_mr O I hOI hB₁ A)]
      exact (dRays (rNe O hB₁) hrQl.symm hrQr.symm O.2 (ljL L hOB₁) (rjL L hQ₁O)
        (coe_ne hBO) hOB₁.symm hQ₁O (coe_ne (mNZ O I hOI hB₁ hAO hBO)) hP₁O hR₁'O
        (coe_ne (mNR O I hOI hB₁ hAI hBO)) hB₁P₁ B.2 AB.2 (rjL L hOB₁)
        (mulP_mr O I hOI hB₁ A) (ljL L hQ₁O) hR₁'r (pMulW O I hOI hB₁ A B hABP₁)
        hpBQ).symm.trans (pAddS O hB₁ B (nmem B.2 hQ₁l)))⟩
  have hR₁'E := (nmem E.2 hR₁'l).symm
  have hpQBC : Parallel P (jL L (nmem BC.2 hQ₁l).symm) (jL L hR₁'E) := by
    have hmem := (eqAddW O hP₁l AB AC E).mp rfl; rw [← hR₁'eq] at hmem
    have h1 : Parallel P (jL L (nmem BC.2 hQ₁l).symm) (jL L hACP₁) := by
      rw [jLs L (nmem BC.2 hQ₁l).symm]; exact (pAddW O hB₁ B C).trans (pMulW O I hOI hB₁ A C hACP₁)
    exact h1.trans (pJM hR₁'E hmem).symm
  by_cases hBCO : BC = O
  · have h_eq : jL L (nmem BC.2 hQ₁l).symm = jL L hQ₁O :=
      (ejL L (nmem BC.2 hQ₁l).symm (ljL L hQ₁O) (vmJR hQ₁O hBCO.symm)).symm
    have hp2 : Parallel P (jL L hQ₁O) (jL L hR₁'E) := pCg h_eq rfl hpQBC
    have hEO : E = O := Subtype.ext (eqPt hrQl
      (hp2.eq_of_mem hR₁'r (ljL L hR₁'E) ▸ rjL L hR₁'E) (rjL L hQ₁O) E.2 O.2)
    change mulW O I hOI hB₁ A BC = E; rw [hBCO, hEO, lineMulWith_zero]
  · have hEO : E ≠ O := fun e => hBCO (Subtype.ext (eqPt hrQl (by
      have hp2 : Parallel P (jL L (nmem BC.2 hQ₁l).symm) (jL L hQ₁O) :=
        (ejL L hR₁'E hR₁'r (vmJR hQ₁O e.symm)) ▸ hpQBC
      rw [← hp2.eq_of_mem (ljL L _) (ljL L hQ₁O)]; exact rjL L _) (rjL L hQ₁O) BC.2 O.2))
    symm; rw [eqMulW]; refine mPJ hEP₁ ?_; rw [jLs L hEP₁, jLs L (nmem BC.2 hB₁)]
    exact (dRays hrQr.symm (rNe O hB₁).symm hrQl (ljL L hOB₁) (rjL L hQ₁O) O.2 hOB₁.symm hQ₁O
      (coe_ne hBCO) hP₁O hR₁'O (coe_ne hEO) hB₁P₁ hQ₁_R₁' (rjL L hOB₁) (mulP_mr O I hOI hB₁ A)
      (ljL L hQ₁O) hR₁'r BC.2 E.2 hpBQ hpQBC).symm
/-- Commutativity of geometric addition `A + B = B + A` in a Desarguesian affine plane. -/
theorem lineAdd_comm {l : L} (O A B : LinePoint P l) : lineAdd O A B = lineAdd O B A := by
  by_cases hAO : A = O; { rw [hAO, zero_lineAdd, lineAdd_zero] }
  by_cases hBO : B = O; { rw [hBO, lineAdd_zero, zero_lineAdd] }
  by_cases hAB : A = B; { rw [hAB] }; obtain ⟨B₁, hB₁⟩ := exists_not_mem_line (P := P) l
  rw [addEq O hB₁ A B, addEq O hB₁ B A]; let R := addP O hB₁ A; let S := addP O hB₁ B
  have hOB₁ := nmem O.2 hB₁; have hRl := addP_nm O hB₁ A; have hSl := addP_nm O hB₁ B
  have hRS : R ≠ S := fun e => hAB (aInj O hB₁ e); have hAR := nmem A.2 hRl
  have hBS := nmem B.2 hSl; have hAS := nmem A.2 hSl; have hBR := nmem B.2 hRl
  have hmR := (ejL L (aNe O hB₁ hAO) (mpL P l B₁) (addP_mp O hB₁ A)).symm
  have hmS := (ejL L (aNe O hB₁ hBO) (mpL P l B₁) (addP_mp O hB₁ B)).symm
  by_cases hpd : Parallel P (jL L hAS) (jL L hBR)
  · let C₁' := addW O hB₁ A B; have hOS := nmem O.2 hSl; have hB₁B := (nmem B.2 hB₁).symm
    have hp1 := dStrips (jNeL (X := O) (Y := A) hB₁ hRl (Ne.symm hAO))
      (jNeL (X := O) (Y := B) hB₁ hSl (Ne.symm hBO))
      (jNeL hRl hSl hAB) (pAddS O hB₁ A hAR).symm
      ((pAddS O hB₁ A hAR).trans (pAddS O hB₁ B hBS).symm) hOB₁ hAR (ljL L hOB₁) (rjL L hOB₁)
      (ljL L hAR) (rjL L hAR) (rjL L hBS) (ljL L hBS)
      (pCg (ejL L (coe_ne (Ne.symm hAO)) O.2 A.2) hmR.symm (ppL P l B₁).symm) (jLs L hBR ▸ hpd)
    have hp2 := dStrips (jNeL (X := O) (Y := B) hB₁ hSl (Ne.symm hBO))
      (jNeL (X := O) (Y := A) hB₁ hRl (Ne.symm hAO))
      (jNeL hRl hSl hAB).symm (pAddS O hB₁ B hBS).symm
      (pCg (jLs L hBS).symm rfl
        (jLs L hBS ▸ (pAddS O hB₁ A hAR).trans (pAddS O hB₁ B hBS).symm).symm)
      hOB₁.symm hBS (rjL L hOB₁) (ljL L hOB₁) (ljL L hBS) (rjL L hBS) (ljL L hAR) (rjL L hAR)
      hp1.symm (pCg (ejL L (coe_ne (Ne.symm hAB)) B.2 A.2)
        (ejL L hRS.symm (addP_mp O hB₁ B) (addP_mp O hB₁ A)) (ppL P l B₁).symm)
    have hRC₁' := (nmem C₁'.2 hRl).symm
    have hpRC : Parallel P (jL L hRC₁') (jL L hB₁B) := pJsym _ _ (pAddW O hB₁ A B)
    have hC₁'O : C₁' ≠ O := fun e => hRS (eqPt (lnNe (ljL L hOS) (nmP' O hB₁)).symm (addP_mp O hB₁
      A) (addP_mp O hB₁ B) (((hpRC.trans hp1.symm).eq_of_mem (rjL L hRC₁') (vmJ hOS e.symm)) ▸
        ljL L hRC₁') (rjL L hOS))
    have hC₁'B : C₁' ≠ B := fun e => aNe O hB₁ hAO (eqPt (lnNe (rjL L hB₁B) (nmP' B hB₁)).symm
      (mpL P l B₁) (addP_mp O hB₁ A) (ljL L hB₁B)
      ((hpRC.eq_of_mem (rjL L hRC₁') (vmJR hB₁B e.symm)) ▸ ljL L hRC₁'))
    rw [eqAddW]; refine mPJ (nmem C₁'.2 hSl) ?_; rw [jLs L (nmem C₁'.2 hSl), jLs L (nmem A.2 hB₁)]
    exact (hp2.trans (dStrips
      (fun e => jNeL hSl hB₁ (Ne.symm hBO) (e.trans (jLs L hB₁B)))
      (fun e => jNeL hSl hRl (Ne.symm hC₁'O) (e.trans (jLs L hRC₁')))
      (fun e => jNeL hB₁ hRl (Ne.symm hC₁'B)
        ((jLs L hB₁B).symm.trans (e.trans (jLs L hRC₁'))))
      hp1 hpRC.symm hOS hB₁B (ljL L hOS) (rjL L hOS) (ljL L hB₁B) (rjL L hB₁B) (ljL L hRC₁')
      (rjL L hRC₁') (jLs L hBS ▸ (pAddS O hB₁ B hBS).symm)
      (pCg hmR.symm (ejL L (coe_ne hC₁'B.symm) B.2 C₁'.2) (ppL P l B₁)))).symm
  · let M := interPoint hpd; have hMAS := interPoint_mem_left hpd
    have hMBR := interPoint_mem_right hpd
    have hMl : M ∉ l := fun hMl => hAB (Subtype.ext ((eqPt (lnNe (rjL L hAS) hSl) hMAS
      (ljL L hAS) hMl A.2).symm.trans (eqPt (lnNe (rjL L hBR) hRl) hMBR (ljL L hBR) hMl B.2)))
    have hMm : M ∉ pL P l B₁ := fun hMm => hRS ((eqPt (lnNe (ljL L hBR) (nmP' B hB₁)) hMBR
      (rjL L hBR) hMm (addP_mp O hB₁ A)).symm.trans
      (eqPt (lnNe (ljL L hAS) (nmP' A hB₁)) hMAS (rjL L hAS) hMm (addP_mp O hB₁ B)))
    have hMB₁ := (nmem (mpL P l B₁) hMm).symm
    have hnpM := npP (npJ (mpL P l B₁) hMm hMB₁.symm) (pCg (jLs L hMB₁).symm rfl (Parallel.refl _))
      (ppL P l B₁).symm
    let C₁' := interPoint hnpM; have hC₁'M := interPoint_mem_left hnpM
    have hC₁'l := interPoint_mem_right hnpM
    have hMAS' : jL L hMB₁ ≠ jL L hAS :=
      fun e => hMm (((ejL L (aNe O hB₁ hBO) (e ▸ rjL L hMB₁) (rjL L hAS)).trans hmS) ▸ hMAS)
    have hMBR' : jL L hMB₁ ≠ jL L hBR :=
      fun e => hMm (((ejL L (aNe O hB₁ hAO) (e ▸ rjL L hMB₁) (rjL L hBR)).trans hmR) ▸ hMBR)
    have hASBR : jL L hAS ≠ jL L hBR := fun e => hpd (e ▸ Parallel.refl _)
    have hleg : ∀ {X Y : LinePoint P l} (hB₁V : B₁ ≠ addP O hB₁ Y) (hXV : X.1 ≠ addP O hB₁ Y)
        (hYU : Y.1 ≠ addP O hB₁ X) (hMXV : jL L hMB₁ ≠ jL L hXV) (hMYU : jL L hMB₁ ≠ jL L hYU)
        (hXY : jL L hXV ≠ jL L hYU) (hMX : M ∈ jL L hXV) (hMY : M ∈ jL L hYU)
        (hmV : pL P l B₁ = jL L hB₁V), addW O hB₁ X Y = ⟨C₁', hC₁'l⟩ :=
      fun {X Y} _ hXV hYU hMXV hMYU hXY hMX hMY hmV => by
        symm; rw [eqAddW]; refine mPJ (nmem hC₁'l (addP_nm O hB₁ X)) ?_; rw [jLs L (nmem Y.2 hB₁)]
        exact (dRays hMXV hMYU hXY (ljL L hMB₁) hMX hMY hMB₁.symm (nmem (addP_mp O hB₁ Y) hMm)
          (nmem Y.2 hMl) (nmem hC₁'l hMl) (nmem X.2 hMl) (nmem (addP_mp O hB₁ X) hMm)
          (nmem hC₁'l hB₁).symm hXV.symm (rjL L hMB₁) hC₁'M (rjL L hXV) (ljL L hXV) (ljL L hYU)
          (rjL L hYU) (pCg hmV (ejL L (fun e => by
            have hX_on : X.1 ∈ jL L hMB₁ := e ▸ hC₁'M
            exact hMXV (eqLn (nmem X.2 hMl).symm (ljL L hMB₁) hX_on hMX (ljL L hXV)))
            hC₁'l X.2) (ppL P l B₁))
          (pCg (jLs L (nmem Y.2 (addP_nm O hB₁ Y))) rfl
            ((pAddS O hB₁ Y _).trans (pAddS O hB₁ X _).symm))).symm
    exact (hleg (aNe O hB₁ hBO) hAS hBR hMAS' hMBR' hASBR hMAS hMBR hmS.symm).trans
      (hleg (aNe O hB₁ hAO) hBR hAS hMBR' hMAS' hASBR.symm hMBR hMAS hmR.symm).symm
/-- Right distributivity `(A + B) * C = A * C + B * C` in a Desarguesian affine plane. -/
theorem lineMul_right_distrib {l : L} (O I : LinePoint P l) (hOI : O ≠ I) (A B C : LinePoint P l) :
    lineMul O I hOI (lineAdd O A B) C = lineAdd O (lineMul O I hOI A C) (lineMul O I hOI B C) := by
  by_cases hCO : C = O; { rw [hCO, lineMul_zero, lineMul_zero, lineMul_zero, zero_lineAdd] }
  by_cases hAO : A = O; { rw [hAO, zero_lineAdd, zero_lineMul, zero_lineAdd] }
  by_cases hBO : B = O; { rw [hBO, lineAdd_zero, zero_lineMul, lineAdd_zero] }
  by_cases hCI : C = I; { rw [hCI, lineMul_one, lineMul_one, lineMul_one] }
  obtain ⟨B₁, hB₁⟩ := exists_not_mem_line (P := P) l
  have hOB₁ := nmem O.2 hB₁; have hIB₁ := nmem I.2 hB₁; have hCB₁ := nmem C.2 hB₁
  let r := jL L hOB₁; let Or : LinePoint P r := ⟨O.1, ljL L hOB₁⟩
  let P_A := mulP O I hOI hB₁ A; let P_B := mulP O I hOI hB₁ B
  let P_AB := mulP O I hOI hB₁ (lineAdd O A B)
  have hPAl := mulP_nm O I hOI hB₁ hAO; have hPBl := mulP_nm O I hOI hB₁ hBO
  let pA : LinePoint P r := ⟨P_A, mulP_mr O I hOI hB₁ A⟩
  let pB : LinePoint P r := ⟨P_B, mulP_mr O I hOI hB₁ B⟩
  let pAB : LinePoint P r := ⟨P_AB, mulP_mr O I hOI hB₁ (lineAdd O A B)⟩
  have hlX : ∀ {X : LinePoint P l} (hXO : X ≠ O), jL L (nmem Or.2 (nmR hB₁ hXO)) = l :=
    fun {X} hXO => (ejL L (nmem Or.2 (nmR hB₁ hXO)) O.2 X.2).symm
  have hrO : jL L (nmem O.2 hPAl) = r := (ejL L _ (ljL L hOB₁) pA.2).symm
  have hproj : ∀ {X Y : LinePoint P l} (hXO : X ≠ O) (hYO : Y ≠ O),
      Y = mulW O I hOI hB₁ B X → (pAB = addW Or (nmR hB₁ hXO) pA pB ↔
        P_AB ∈ pL P (jL L (nmem X.2 hB₁)) (addP O hPAl Y)) := by
    intro X Y hXO hYO hYeq; have hXr := nmR hB₁ hXO; have hXB₁ := nmem X.2 hB₁
    let Q := addP Or hXr pA; let W := addP O hPAl Y
    have hQl : Q ∈ pL P l P_A := hlX hXO ▸ addP_ms Or hXr pA
    have hWr : W ∈ pL P r Y.1 := hrO ▸ addP_ms O hPAl Y
    have hWnr := nmP (ppL P r Y.1) (pNe (nmR hB₁ hYO)) hWr
    have hnpW := npP (fun hpar => by
      have hc := ljL L hXB₁; rw [hpar.eq_of_mem (rjL L hXB₁) (rjL L hOB₁)] at hc; exact hXr hc)
      (ppL P _ W) (Parallel.refl r)
    let P' := interPoint hnpW; have hP'p := interPoint_mem_left hnpW
    have hP'r := interPoint_mem_right hnpW; have hP'eq : P' = (addW Or hXr pA pB).1 := by
      by_cases hBI : B = I
      · have hPBeq : P_B = B₁ := by dsimp [P_B]; rw [hBI]; exact mulAuxPoint_one O I hOI hB₁
        have hY_eq : Y = X := hYeq.trans (by rw [hBI]; exact one_lineMulWith O I hOI hB₁ X)
        have hW_mem : W ∈ pL P r X.1 :=
          Eq.subst (motive := fun z : LinePoint P l => W ∈ pL P r z.1) hY_eq hWr
        have hWeq : W = Q := (eq_interPoint_iff (not_parallel_add_aux Or hXr pA)).mpr
          ⟨hW_mem, (hlX hXO).symm ▸ addP_mp O hPAl Y⟩
        have hleq : jL L (nmem pB.2 hXr) = jL L hXB₁ :=
          (ejL L _ (by dsimp [pB]; rw [hPBeq]; exact rjL L hXB₁) (ljL L hXB₁)).symm
        exact eqPt (fun (e : pL P (jL L hXB₁) W = r) => hnpW (e ▸ Parallel.refl _)) hP'p
          (by rw [hWeq, ← hleq]; exact (eqAddW Or hXr pA pB _).mp rfl) hP'r (addW Or hXr pA pB).2
      · have hQX := nmem X.2 (nmP (ppL P l P_A) (pNe hPAl) hQl)
        have hWY := nmem Y.2 (addP_nm O hPAl Y); have hQP' := (nmem hP'r (addP_nm Or hXr pA)).symm
        have hWP' := (nmem hP'r hWnr).symm; have hYX := hYeq ▸ (mNR O I hOI hB₁ hBI hXO).symm
        have hmXY : pL P r X.1 ≠ pL P r Y.1 := fun e => by
          have hY_mem : Y.1 ∈ pL P r X.1 := e ▸ mpL P r Y.1
          have hX_mem : X.1 ∈ pL P r Y.1 := e.symm ▸ mpL P r X.1
          have hne_l : pL P r Y.1 ≠ l := fun e' => npJ O.2 hB₁ hOB₁
            (pCg rfl e' (ppL P r Y.1).symm)
          exact hYX (Subtype.ext (eqPt hne_l (mpL P r Y.1) hX_mem Y.2 X.2))
        have hQW : Q ≠ W := fun e => by
          have hQ_mem : Q ∈ pL P r Y.1 :=
            Eq.subst (motive := fun x => x ∈ pL P r Y.1) e.symm hWr
          exact hmXY ((epL P (addP_mp Or hXr pA) (ppL P r X.1)).trans
            (epL P hQ_mem (ppL P r Y.1)).symm)
        have hpD := dJoin (hAB := coe_ne hYX.symm) (hA'B' := hQW) (hBC := nmem Y.2 hPBl)
          (hB'C' := hWP') (hAC := nmem X.2 hPBl) (hA'C' := hQP') hmXY (pNe hXr)
          (pNe (nmR hB₁ hYO)) ((ppL P r X.1).trans (ppL P r Y.1).symm) (ppL P r Y.1) hQX hWY
          (mpL P r X.1) (addP_mp Or hXr pA) (mpL P r Y.1) hWr pB.2 hP'r
          (pCg (ejL L (coe_ne hYX.symm) X.2 Y.2) (ejL L hQW hQl (addP_mp O hPAl Y))
            (ppL P l P_A).symm)
          (by have hmem : Y.1 ∈ pL P (jL L hXB₁) P_B := hYeq ▸ (eqMulW O I hOI hB₁ B X _).mp rfl
              rw [← ejL L (nmem Y.2 hPBl) hmem (mpL P _ P_B), ← ejL L hWP' (mpL P _ W) hP'p]
              exact (ppL P (jL L hXB₁) P_B).trans (ppL P (jL L hXB₁) W).symm)
        have hUne := nmem (addW Or hXr pA pB).2 (addP_nm Or hXr pA)
        have hpU := (pJ hUne ((eqAddW Or hXr pA pB _).mp rfl)).symm
        rw [jLs L (nmem pB.2 hXr)] at hpU
        have hlQP : jL L hQP' = jL L hUne.symm := by
          rw [jLs L hUne.symm]; exact (hpD.symm.trans hpU).eq_of_mem (ljL L hQP') (rjL L hUne)
        have hnp_r_QP' := npP (fun hpar => by
          have hc := ljL L (nmem X.2 hPBl)
          rw [← hpar.eq_of_mem pB.2 (rjL L (nmem X.2 hPBl))] at hc; exact hXr hc)
          (Parallel.refl r) hpD.symm
        exact eqPt (fun (e : r = jL L hQP') => hnp_r_QP' (e ▸ Parallel.refl r))
          hP'r (addW Or hXr pA pB).2 (rjL L hQP') (hlQP ▸ rjL L _)
    exact ⟨fun hp => by
        have h : P_AB = (addW Or hXr pA pB).1 := congrArg Subtype.val hp
        rw [← hP'eq] at h
        exact Eq.subst (motive := fun x => x ∈ pL P (jL L hXB₁) W) h.symm hP'p,
      fun hmem => Subtype.ext (hP'eq ▸ eqPt (fun (e : pL P (jL L hXB₁) W = r) =>
        hnpW (e ▸ Parallel.refl _)) hmem hP'p pAB.2 hP'r)⟩
  have hVAB : P_AB ∈ pL P (jL L hIB₁) (addP O hPAl B) := by
    have hmem : (lineAdd O A B).1 ∈ pL P (jL L (nmem A.2 hPAl)) (addP O hPAl B) := by
      rw [(lineAdd_comm O A B).trans (addEq O hPAl B A)]; exact (eqAddW O hPAl B A _).mp rfl
    rw [epL P (mpL P _ (addP O hPAl B)) ((ppL P _ (addP O hPAl B)).trans
      (pMulS O I hOI hB₁ A (nmem A.2 hPAl)).symm)] at hmem
    rw [epL P hmem (ppL P (jL L hIB₁) _)]; exact mulP_ms O I hOI hB₁ _
  let AC := lineMul O I hOI A C; let BC := lineMul O I hOI B C; have hACeq := mulEq O I hOI hB₁ A C
  have hBCeq := mulEq O I hOI hB₁ B C
  have hPABW := (hproj hCO (by rw [hBCeq]; exact mNZ O I hOI hB₁ hBO hCO) hBCeq).mp
    (((hproj hOI.symm hBO (lineMulWith_one O I hOI hB₁ B).symm).mpr hVAB).trans
      ((addEq Or (nmR hB₁ hOI.symm) pA pB).symm.trans (addEq Or (nmR hB₁ hCO) pA pB)))
  rw [mulEq O I hOI hB₁ (lineAdd O A B) C, lineAdd_comm O AC BC, addEq O hPAl BC AC]; symm
  rw [eqMulW]; have hpAC : Parallel P (jL L (nmem AC.2 hPAl)) (jL L hCB₁) := by
    rw [jLs L _]; refine pJs _ ?_; dsimp [AC]; rw [hACeq]; exact (eqMulW O I hOI hB₁ A C _).mp rfl
  have hep1 := epL P (mpL P _ (addP O hPAl BC)) ((ppL P _ (addP O hPAl BC)).trans hpAC)
  have hep2 := epL P hPABW (ppL P (jL L hCB₁) (addP O hPAl BC))
  change (addW O hPAl BC AC).1 ∈ pL P (jL L hCB₁) P_AB
  have hmem := (eqAddW O hPAl BC AC _).mp rfl; rwa [← hep2, ← hep1]
/-- Auxiliary line-arithmetic property in a Desarguesian affine plane. -/
lemma neg_lineAdd_cancel {l : L} (O A : LinePoint P l) : lineAdd O (lineNeg O A) A = O :=
  (lineAdd_comm O (lineNeg O A) A).trans (lineAdd_neg_cancel O A)
/-- Commutativity of geometric multiplication `A * B = B * A` in a Pappian affine plane, proved
directly via Pappus's hexagon condition (`IsPappianAffinePlane.pappus`). -/
theorem lineMul_comm [IsPappianAffinePlane P L] {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    (A B : LinePoint P l) : lineMul O I hOI A B = lineMul O I hOI B A := by
  by_cases hAO : A = O; { rw [hAO, zero_lineMul, lineMul_zero] }
  by_cases hBO : B = O; { rw [hBO, lineMul_zero, zero_lineMul] }
  by_cases hAI : A = I; { rw [hAI, one_lineMul, lineMul_one] }
  by_cases hBI : B = I; { rw [hBI, lineMul_one, one_lineMul] }; by_cases hAB : A = B; { rw [hAB] }
  obtain ⟨B₁, hB₁⟩ := exists_not_mem_line (P := P) l
  rw [mulEq O I hOI hB₁ A B, mulEq O I hOI hB₁ B A]; let C := mulW O I hOI hB₁ A B
  have hCO := mNZ O I hOI hB₁ hAO hBO; have hBC := mNR O I hOI hB₁ hAI hBO
  let P_A := mulP O I hOI hB₁ A; let P_B := mulP O I hOI hB₁ B
  have hOB₁ := nmem O.2 hB₁; have hIB₁ := nmem I.2 hB₁; have hBB₁ := nmem B.2 hB₁
  have hAB₁ := nmem A.2 hB₁; have hPA_l := mulP_nm O I hOI hB₁ hAO
  have hPB_l := mulP_nm O I hOI hB₁ hBO
  have hPB_PA : P_B ≠ P_A := fun e => hAB (mInj O I hOI hB₁ e.symm)
  have hAC : A ≠ C := fun hAC' => by
    have hAP_A := nmem A.2 hPA_l
    have hmem : A.1 ∈ pL P (jL L hBB₁) P_A := by
      have hC_mem := (eqMulW O I hOI hB₁ A B C).mp rfl
      exact Eq.subst (motive := fun z : LinePoint P l => z.1 ∈ pL P (jL L hBB₁) P_A)
        hAC'.symm hC_mem
    have hpar_AB : Parallel P (jL L hIB₁.symm) (jL L hBB₁) := by
      rw [← jLs L hIB₁]; refine (pMulS O I hOI hB₁ A hAP_A).trans ?_
      rw [jLs L hAP_A]; exact pJs hAP_A.symm hmem
    exact hBI (Subtype.ext (eqPt (jNe hBB₁ hB₁).symm B.2 I.2 (ljL L hBB₁)
      ((hpar_AB.eq_of_mem (ljL L hIB₁.symm) (rjL L hBB₁)) ▸ rjL L hIB₁.symm)))
  have hPB_CO := (nmem C.2 hPB_l).symm; have hAP_A := nmem A.2 hPA_l
  have hBP_B := nmem B.2 hPB_l; have hCP_A := nmem C.2 hPA_l
  rw [eqMulW]; refine mPJ (nmem C.2 (mulP_nm O I hOI hB₁ hBO)) ?_; rw [jLs L hPB_CO.symm]
  exact (IsPappianAffinePlane.pappus (rNe O hB₁) A.2 B.2 C.2 (nmR hB₁ hAO) (nmR hB₁ hBO)
    (nmR hB₁ hCO) (mulP_mr O I hOI hB₁ B) (mulP_mr O I hOI hB₁ A) (rjL L hOB₁) hPB_l hPA_l hB₁
    (coe_ne hAB) (coe_ne hBC) (coe_ne hAC) hPB_PA (mNe O I hOI hB₁ hAI).symm
    (mNe O I hOI hB₁ hBI).symm ⟨ljL L hAP_A, rjL L hAP_A⟩ ⟨rjL L hBP_B, ljL L hBP_B⟩
    ⟨ljL L hBB₁, rjL L hBB₁⟩ ⟨rjL L hCP_A, ljL L hCP_A⟩ ⟨ljL L hAB₁, rjL L hAB₁⟩
    ⟨ljL L hPB_CO, rjL L hPB_CO⟩
    ((pMulS O I hOI hB₁ A hAP_A).symm.trans (pMulS O I hOI hB₁ B hBP_B))
    (pMulW O I hOI hB₁ A B hCP_A)).symm
/-- Skew-field (`DivisionRing`) structure on the points `LinePoint P l` of a line `l` with
distinct origin `O ≠ I` in any Desarguesian affine plane. -/
@[instance_reducible]
noncomputable def divisionRingOfLine {l : L} (O I : LinePoint P l) (hOI : O ≠ I) :
    DivisionRing (LinePoint P l) where
  add := lineAdd O; add_assoc := lineAdd_assoc O; zero := O; zero_add := zero_lineAdd O
  add_zero := lineAdd_zero O; nsmul := @nsmulRec _ ⟨O⟩ ⟨lineAdd O⟩; neg := lineNeg O
  zsmul := fun n x => @zsmulRec _ ⟨O⟩ ⟨lineAdd O⟩ ⟨lineNeg O⟩ (@nsmulRec _ ⟨O⟩ ⟨lineAdd O⟩) n x
  neg_add_cancel := neg_lineAdd_cancel O; add_comm := lineAdd_comm O; mul := lineMul O I hOI
  left_distrib := lineMul_left_distrib O I hOI; right_distrib := lineMul_right_distrib O I hOI
  zero_mul := zero_lineMul O I hOI; mul_zero := lineMul_zero O I hOI
  mul_assoc := lineMul_assoc O I hOI; one := I; one_mul := one_lineMul O I hOI
  mul_one := lineMul_one O I hOI; inv := lineInv O I hOI; exists_pair_ne := ⟨O, I, hOI⟩
  mul_inv_cancel _ ha := lineMul_inv_cancel O I hOI ha; inv_zero := lineInv_zero O I hOI
  nnqsmul := _; qsmul := _
/-- Commutative `Field` structure on `LinePoint P l` when the Desarguesian affine plane is
additionally Pappian (`IsPappianAffinePlane`). -/
@[instance_reducible]
noncomputable def fieldOfLine [IsPappianAffinePlane P L] {l : L}
    (O I : LinePoint P l) (hOI : O ≠ I) : Field (LinePoint P l) where
  toDivisionRing := divisionRingOfLine O I hOI; mul_comm := lineMul_comm O I hOI
/-- Canonical `DivisionRing` instance on `LinePoint P (lineOI L hOI)` in a Desarguesian affine
plane. -/
@[instance_reducible]
noncomputable def instDivisionRingLinePoint {O I : P} (hOI : O ≠ I) :
    DivisionRing (LinePoint P (lineOI L hOI)) :=
  divisionRingOfLine (originOf hOI) (unitOf hOI)
    (_root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI)
scoped[Papers.arxiv_2209_14241] attribute [instance] instDivisionRingLinePoint
/-- Canonical `Field` instance on `LinePoint P (lineOI L hOI)` in a Pappian Desarguesian affine
plane. -/
@[instance_reducible]
noncomputable def instFieldLinePoint [IsPappianAffinePlane P L] {O I : P} (hOI : O ≠ I) :
    Field (LinePoint P (lineOI L hOI)) :=
  fieldOfLine (originOf hOI) (unitOf hOI)
    (_root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI)
scoped[Papers.arxiv_2209_14241] attribute [instance] instFieldLinePoint

/-- Synthetic `lineAdd` on `lineOI L hOI` coincides with `Configuration.AffinePlane.lineAdd`. -/
theorem lineAdd_eq_configuration_lineAdd {O I B₁ : P} (hOI : O ≠ I)
    (hB₁ : B₁ ∉ lineOI L hOI) (A B : LinePoint P (lineOI L hOI)) :
    lineAdd (originOf hOI) A B = _root_.Configuration.AffinePlane.lineAdd hOI hB₁ A B :=
  (lineAdd_eq_lineAddWith (originOf hOI) hB₁ A B).trans
    (lineAddWith_eq_configuration_lineAdd hOI hB₁ A B)

/-- Synthetic `lineMul` on `lineOI L hOI` coincides with `Configuration.AffinePlane.lineMul`. -/
theorem lineMul_eq_configuration_lineMul {O I B₁ : P} (hOI : O ≠ I)
    (hB₁ : B₁ ∉ lineOI L hOI) (A B : LinePoint P (lineOI L hOI)) :
    lineMul (originOf hOI) (unitOf hOI)
        (_root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI) A B =
      _root_.Configuration.AffinePlane.lineMul hOI hB₁ A B :=
  (lineMul_eq_lineMulWith (originOf hOI) (unitOf hOI)
    (_root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI) hB₁ A B).trans
    (lineMulWith_eq_configuration_lineMul hOI hB₁ A B)

/-- The synthetic geometric operations `(originOf hOI, unitOf hOI, lineAdd, lineMul)` on
`LinePoint P (lineOI L hOI)` satisfy `Configuration.IsSkewFieldOps` under standard Lean axioms. -/
theorem line_isSkewFieldOps {O I : P} (hOI : O ≠ I) :
    _root_.Configuration.IsSkewFieldOps (LinePoint P (lineOI L hOI))
      (originOf hOI) (unitOf hOI) (lineAdd (originOf hOI))
      (lineMul (originOf hOI) (unitOf hOI)
        (_root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI)) := by
  rw [_root_.Configuration.isSkewFieldOps_def]
  have hOI' : (originOf hOI : LinePoint P (lineOI L hOI)) ≠ unitOf hOI :=
    _root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI
  refine ⟨lineAdd_assoc (originOf hOI), lineAdd_comm (originOf hOI),
    fun A => ⟨zero_lineAdd (originOf hOI) A, lineNeg (originOf hOI) A,
      lineAdd_neg_cancel (originOf hOI) A⟩,
    lineMul_assoc (originOf hOI) (unitOf hOI) hOI',
    fun A => ⟨one_lineMul (originOf hOI) (unitOf hOI) hOI' A,
      lineMul_one (originOf hOI) (unitOf hOI) hOI' A⟩,
    fun A hAO => ⟨lineInv (originOf hOI) (unitOf hOI) hOI' A,
      lineMul_inv_cancel (originOf hOI) (unitOf hOI) hOI' hAO, ?_⟩,
    fun A B C => ⟨lineMul_left_distrib (originOf hOI) (unitOf hOI) hOI' A B C,
      lineMul_right_distrib (originOf hOI) (unitOf hOI) hOI' A B C⟩⟩
  let _ : DivisionRing (LinePoint P (lineOI L hOI)) :=
    divisionRingOfLine (originOf hOI) (unitOf hOI) hOI'
  exact inv_mul_cancel₀ hAO
end LineSkewField
end Papers.arxiv_2209_14241
