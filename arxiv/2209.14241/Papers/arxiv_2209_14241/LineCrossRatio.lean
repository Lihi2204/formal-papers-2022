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
public import Papers.arxiv_2209_14241.LineSkewField
public import Papers.arxiv_2209_14241.PointRatios
public import Papers.arxiv_2209_14241.CrossRatio
public import Papers.arxiv_2209_14241.CrossRatioIdentities

/-!
# Synthetic Line Cross-Ratio Geometry in Desarguesian and Pappian Affine Planes

Specializes the skew-field algebra, two-point and three-point ratio calculus, and affine and
projective cross-ratio geometry directly to the points `LinePoint P (lineOI L hOI)` of a line
$\ell^{OI}$ with origin `originOf hOI` and unit `unitOf hOI` in any Desarguesian affine plane
`[Configuration.AffinePlane P L] [IsDesarguesianAffinePlane P L]` and any Pappian Desarguesian
affine plane `[IsPappianAffinePlane P L]`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2209.14241».lineOISkewField`, `Papers.«arxiv-2209.14241».lineOIField`: skew-field
  and field instances on `LinePoint P (lineOI L hOI)`.
- `Papers.«arxiv-2209.14241».line_center_comm`, `Papers.«arxiv-2209.14241».line_center_mul_comm`,
  `Papers.«arxiv-2209.14241».line_mem_centralizer_iff`,
  `Papers.«arxiv-2209.14241».line_conjugacySet_eq_singleton_of_mem_center`: center, centralizer,
  and conjugacy classes on `lineOI L hOI`.
- `Papers.«arxiv-2209.14241».line_twoPointRatio_eq_swap_iff`,
  `Papers.«arxiv-2209.14241».line_threePointRatio_inv`,
  `Papers.«arxiv-2209.14241».line_threePointRatio_inv_pappian`: synthetic two-point and
  three-point ratio identities on `lineOI L hOI`.
- `Papers.«arxiv-2209.14241».line_projCrossRatio_infty`,
  `Papers.«arxiv-2209.14241».line_projCrossRatio_infty_first_eq_inv_threePointRatio`,
  `Papers.«arxiv-2209.14241».line_existsUnique_crossRatio_eq`,
  `Papers.«arxiv-2209.14241».line_existsUnique_projCrossRatio_eq`,
  `Papers.«arxiv-2209.14241».line_crossRatio_perms`,
  `Papers.«arxiv-2209.14241».line_crossRatio_inv`,
  `Papers.«arxiv-2209.14241».line_crossRatio_inv_mem_conjugacySet`,
  `Papers.«arxiv-2209.14241».line_crossRatio_eq_swap_pairs_iff`,
  `Papers.«arxiv-2209.14241».line_exists_crossRatio_ne_swap_pairs`,
  `Papers.«arxiv-2209.14241».line_crossRatio_swap_pairs_of_center_or_centralizer`: synthetic
  affine and projective cross-ratio theorems on `lineOI L hOI`.

## Source correspondence

Compiled source `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`
(`arXiv:2209.14241v1`), Sections 1.3–1.4 and Section 2 specialized to `ℓ^{OI}`:
- Section 1.3 (`lines 222–261`): `line_center_comm` through
  `line_conjugacySet_eq_singleton_of_mem_center`.
- Section 1.4 (`lines 263–458`): `line_twoPointRatio_*` and `line_threePointRatio_*`.
- Section 2 (`lines 477–1011`): `line_crossRatio_*` and `line_projCrossRatio_*`.

## Formalization notes

Carries the sharp repaired forms of the source statements directly to `LinePoint P (lineOI L hOI)`
(see `Papers/arxiv-2209.14241/README.md`).
-/

public section

namespace Papers.arxiv_2209_14241

open scoped OnePoint Papers.arxiv_2209_14241

/-! ### Skew-field and field structures on `LinePoint P (lineOI L hOI)` -/

section LineCoordinatization

variable {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
  [IsDesarguesianAffinePlane P L]

/-- The skew field (`DivisionRing`) on the points `LinePoint P (lineOI L hOI)` of the line
$\ell^{OI}$ with origin `originOf hOI` and unit `unitOf hOI` in a Desarguesian affine plane. -/
@[instance_reducible, expose] noncomputable def lineOISkewField {O I : P} (hOI : O ≠ I) :
    DivisionRing (LinePoint P (lineOI L hOI)) :=
  divisionRingOfLine (originOf hOI) (unitOf hOI)
    (_root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI)

/-- The commutative field (`Field`) on the points `LinePoint P (lineOI L hOI)` of the line
$\ell^{OI}$ with origin `originOf hOI` and unit `unitOf hOI` in a Pappian Desarguesian affine
plane. -/
@[instance_reducible, expose] noncomputable def lineOIField [IsPappianAffinePlane P L]
    {O I : P} (hOI : O ≠ I) : Field (LinePoint P (lineOI L hOI)) :=
  fieldOfLine (originOf hOI) (unitOf hOI)
    (_root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI)

/-- The zero element of `LinePoint P (lineOI L hOI)` is `originOf hOI`. -/
@[simp] theorem lineOISkewField_zero {O I : P} (hOI : O ≠ I) :
    (0 : LinePoint P (lineOI L hOI)) = originOf hOI := rfl

/-- The unit element of `LinePoint P (lineOI L hOI)` is `unitOf hOI`. -/
@[simp] theorem lineOISkewField_one {O I : P} (hOI : O ≠ I) :
    (1 : LinePoint P (lineOI L hOI)) = unitOf hOI := rfl

omit [IsDesarguesianAffinePlane P L] in
/-- Origin and unit on `lineOI L hOI` are distinct points. -/
theorem originOf_ne_unitOf {O I : P} (hOI : O ≠ I) :
    (originOf hOI : LinePoint P (lineOI L hOI)) ≠ unitOf hOI :=
  _root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI

/-- Addition on `LinePoint P (lineOI L hOI)` coincides with synthetic geometric addition. -/
theorem lineOISkewField_add {O I : P} (hOI : O ≠ I) (A B : LinePoint P (lineOI L hOI)) :
    A + B = lineAdd (originOf hOI) A B := rfl

/-- Multiplication on `LinePoint P (lineOI L hOI)` coincides with synthetic multiplication. -/
theorem lineOISkewField_mul {O I : P} (hOI : O ≠ I) (A B : LinePoint P (lineOI L hOI)) :
    A * B = lineMul (originOf hOI) (unitOf hOI)
      (_root_.Configuration.AffinePlane.lineZero_ne_lineOne hOI) A B := rfl

end LineCoordinatization

/-! ### Center, centralizers, and conjugacy classes on `LinePoint P (lineOI L hOI)` -/

section LineCenterAndCentralizer

variable {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
  [IsDesarguesianAffinePlane P L]

/-- Any two points in the center `Subfield.center (LinePoint P (lineOI L hOI))` commute under
geometric multiplication. -/
theorem line_center_comm {O I : P} (hOI : O ≠ I)
    {A B : LinePoint P (lineOI L hOI)}
    (hA : A ∈ Subfield.center (LinePoint P (lineOI L hOI)))
    (hB : B ∈ Subfield.center (LinePoint P (lineOI L hOI))) :
    A * B = B * A :=
  center_comm_of_mem hA hB

/-- Multiplication in the center `Subfield.center (LinePoint P (lineOI L hOI))` is commutative. -/
theorem line_center_mul_comm {O I : P} (hOI : O ≠ I)
    (A B : Subfield.center (LinePoint P (lineOI L hOI))) :
    A * B = B * A :=
  center_mul_comm A B

/-- A point `A` on `lineOI L hOI` lies in the centralizer of `p` if and only if `p * A = A * p`. -/
theorem line_mem_centralizer_iff {O I : P} (hOI : O ≠ I)
    {p A : LinePoint P (lineOI L hOI)} :
    A ∈ Subfield.centralizer ({p} : Set (LinePoint P (lineOI L hOI))) ↔ p * A = A * p :=
  mem_centralizer_singleton_iff

/-- If `A` belongs to the centralizer `Subfield.centralizer {p}` on `lineOI L hOI`, then `p` and
`A` commute under geometric multiplication. -/
theorem line_centralizer_mul_comm {O I : P} (hOI : O ≠ I)
    {p A : LinePoint P (lineOI L hOI)}
    (hA : A ∈ Subfield.centralizer ({p} : Set (LinePoint P (lineOI L hOI)))) :
    p * A = A * p :=
  mem_centralizer_singleton_iff.mp hA

/-- Conjugating a central point `p ∈ Subfield.center (LinePoint P (lineOI L hOI))` by any
point `q ≠ originOf hOI` leaves `p` invariant. -/
theorem line_conj_eq_self_of_mem_center {O I : P} (hOI : O ≠ I)
    {p q : LinePoint P (lineOI L hOI)}
    (hp : p ∈ Subfield.center (LinePoint P (lineOI L hOI)))
    (hq : q ≠ originOf hOI) :
    q⁻¹ * p * q = p :=
  conj_eq_self_of_mem_center hp hq

/-- The conjugacy class of a central point `p` on `lineOI L hOI` is the singleton `{p}`. -/
theorem line_conjugacySet_eq_singleton_of_mem_center {O I : P} (hOI : O ≠ I)
    {p : LinePoint P (lineOI L hOI)}
    (hp : p ∈ Subfield.center (LinePoint P (lineOI L hOI))) :
    conjugacySet p = {p} :=
  conjugacySet_eq_singleton_of_mem_center hp

end LineCenterAndCentralizer

/-! ### Two-point ratios on `LinePoint P (lineOI L hOI)` -/

section LineTwoPointRatio

variable {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
  [IsDesarguesianAffinePlane P L]

/-- Definitional expansion of the two-point ratio `twoPointRatio A B = B⁻¹ * A` on
`LinePoint P (lineOI L hOI)`. -/
theorem line_twoPointRatio_def {O I : P} (hOI : O ≠ I)
    (A B : LinePoint P (lineOI L hOI)) :
    twoPointRatio A B = B⁻¹ * A :=
  rfl

/-- For any target point `R` and any `B ≠ originOf hOI` on `lineOI L hOI`, there is a unique
point `A` on `lineOI L hOI` such that `twoPointRatio A B = R`. -/
theorem line_existsUnique_twoPointRatio_eq {O I : P} (hOI : O ≠ I)
    (R : LinePoint P (lineOI L hOI))
    {B : LinePoint P (lineOI L hOI)} (hB : B ≠ originOf hOI) :
    ∃! A : LinePoint P (lineOI L hOI), twoPointRatio A B = R :=
  existsUnique_twoPointRatio_eq R hB

/-- Inverting the two-point ratio of two points `A, B ≠ originOf hOI` on `lineOI L hOI` swaps
its arguments: `(twoPointRatio A B)⁻¹ = twoPointRatio B A`. -/
theorem line_inv_twoPointRatio {O I : P} (hOI : O ≠ I)
    {A B : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI) :
    (twoPointRatio A B)⁻¹ = twoPointRatio B A :=
  inv_twoPointRatio hA hB

/-- Additivity of the two-point ratio on `LinePoint P (lineOI L hOI)` in the first argument. -/
theorem line_twoPointRatio_add {O I : P} (hOI : O ≠ I)
    (A B C : LinePoint P (lineOI L hOI)) :
    twoPointRatio (A + B) C = twoPointRatio A C + twoPointRatio B C :=
  twoPointRatio_add A B C

/-- Left-argument product rule `twoPointRatio (A * B) C = twoPointRatio A C * B` on
`LinePoint P (lineOI L hOI)`. -/
theorem line_twoPointRatio_mul_left {O I : P} (hOI : O ≠ I)
    (A B C : LinePoint P (lineOI L hOI)) :
    twoPointRatio (A * B) C = twoPointRatio A C * B :=
  twoPointRatio_mul_left A B C

/-- Right-argument product rule `twoPointRatio A (B * C) = C⁻¹ * twoPointRatio A B` on
`LinePoint P (lineOI L hOI)`. -/
theorem line_twoPointRatio_mul_right {O I : P} (hOI : O ≠ I)
    (A B C : LinePoint P (lineOI L hOI)) :
    twoPointRatio A (B * C) = C⁻¹ * twoPointRatio A B :=
  twoPointRatio_mul_right A B C

/-- Two points `A, B ≠ originOf hOI` on `lineOI L hOI` satisfy
`twoPointRatio A B = twoPointRatio B A` if and only if `A = B` or `A = -B`. -/
theorem line_twoPointRatio_eq_swap_iff {O I : P} (hOI : O ≠ I)
    {A B : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI) :
    twoPointRatio A B = twoPointRatio B A ↔ A = B ∨ A = -B :=
  twoPointRatio_eq_swap_iff hA hB

/-- In a Pappian Desarguesian affine plane, two points `A, B ≠ originOf hOI` on `lineOI L hOI`
satisfy `twoPointRatio A B = twoPointRatio B A` if and only if `A = B` or `A = -B`. -/
theorem line_twoPointRatio_eq_swap_iff_pappian [IsPappianAffinePlane P L]
    {O I : P} (hOI : O ≠ I)
    {A B : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI) :
    twoPointRatio A B = twoPointRatio B A ↔ A = B ∨ A = -B := by
  let _ : Field (LinePoint P (lineOI L hOI)) := instFieldLinePoint hOI
  have hA0 : A ≠ 0 := hA
  have hB0 : B ≠ 0 := hB
  refine ⟨fun h => ?_, ?_⟩
  · have hsq : A ^ 2 = B ^ 2 := by
      rw [sq, sq]
      calc
        A * A = A * (B * (B⁻¹ * A)) := by rw [mul_inv_cancel_left₀ hB0]
        _ = A * (B * (A⁻¹ * B)) := by rw [← twoPointRatio_def, ← twoPointRatio_def, h]
        _ = B * (A * A⁻¹) * B := by
          rw [mul_left_comm A B (A⁻¹ * B)]
          simp only [mul_assoc]
        _ = B * B := by rw [mul_inv_cancel₀ hA0, mul_one]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  · rintro (rfl | rfl)
    · rfl
    · simp only [twoPointRatio_def, inv_neg, neg_mul, mul_neg]

/-- For any point `B ≠ originOf hOI` on `lineOI L hOI`, the two-point ratio map
`X ↦ twoPointRatio X B` is a bijection on `LinePoint P (lineOI L hOI)`. -/
theorem line_twoPointRatio_bijective {O I : P} (hOI : O ≠ I)
    {B : LinePoint P (lineOI L hOI)} (hB : B ≠ originOf hOI) :
    Function.Bijective (fun X : LinePoint P (lineOI L hOI) ↦ twoPointRatio X B) :=
  (twoPointRatioEquiv hB).bijective

/-- For `B ≠ originOf hOI` on `lineOI L hOI`, the image `{twoPointRatio X B | X}` forms a
subfield of `LinePoint P (lineOI L hOI)` (equal to `⊤`). -/
noncomputable def line_twoPointRatioSubfield {O I : P} (hOI : O ≠ I)
    {B : LinePoint P (lineOI L hOI)} (hB : B ≠ originOf hOI) :
    Subfield (LinePoint P (lineOI L hOI)) :=
  twoPointRatioSubfield hB

/-- For `B ≠ originOf hOI`, `line_twoPointRatioSubfield hOI hB` equals `⊤`. -/
@[simp]
theorem line_twoPointRatioSubfield_eq_top {O I : P} (hOI : O ≠ I)
    {B : LinePoint P (lineOI L hOI)} (hB : B ≠ originOf hOI) :
    line_twoPointRatioSubfield hOI hB = ⊤ :=
  twoPointRatioSubfield_eq_top hB

end LineTwoPointRatio

/-! ### Three-point ratios on `LinePoint P (lineOI L hOI)` -/

section LineThreePointRatio

variable {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
  [IsDesarguesianAffinePlane P L]

/-- Definitional expansion of the three-point ratio `threePointRatio A B C = (B - C)⁻¹ * (A - C)`
on `LinePoint P (lineOI L hOI)`. -/
theorem line_threePointRatio_def {O I : P} (hOI : O ≠ I)
    (A B C : LinePoint P (lineOI L hOI)) :
    threePointRatio A B C = (B - C)⁻¹ * (A - C) :=
  rfl

/-- Negating three points on `lineOI L hOI` preserves their three-point ratio. -/
theorem line_threePointRatio_neg {O I : P} (hOI : O ≠ I)
    (A B C : LinePoint P (lineOI L hOI)) :
    threePointRatio (-A) (-B) (-C) = threePointRatio A B C :=
  threePointRatio_neg A B C

/-- Inverting the three-point ratio of three points on `lineOI L hOI` swaps its first two
arguments: `(threePointRatio A B C)⁻¹ = threePointRatio B A C`. -/
theorem line_inv_threePointRatio {O I : P} (hOI : O ≠ I)
    (A B C : LinePoint P (lineOI L hOI)) :
    (threePointRatio A B C)⁻¹ = threePointRatio B A C :=
  inv_threePointRatio A B C

/-- For nonzero points `A, B, C ≠ originOf hOI` on `lineOI L hOI` with `B ≠ C`, the three-point
ratio of their geometric inverses satisfies
`threePointRatio A⁻¹ B⁻¹ C⁻¹ = B * threePointRatio A B C * A⁻¹`. -/
theorem line_threePointRatio_inv {O I : P} (hOI : O ≠ I)
    {A B C : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI) (hC : C ≠ originOf hOI) (hBC : B ≠ C) :
    threePointRatio A⁻¹ B⁻¹ C⁻¹ = B * threePointRatio A B C * A⁻¹ :=
  threePointRatio_inv hA hB hC hBC

/-- In a Pappian Desarguesian affine plane, for nonzero points `A, B, C ≠ originOf hOI` on
`lineOI L hOI` with `B ≠ C`,
`threePointRatio A⁻¹ B⁻¹ C⁻¹ = threePointRatio A B C * threePointRatio B A (originOf hOI)`. -/
theorem line_threePointRatio_inv_pappian [IsPappianAffinePlane P L]
    {O I : P} (hOI : O ≠ I)
    {A B C : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI) (hC : C ≠ originOf hOI) (hBC : B ≠ C) :
    threePointRatio A⁻¹ B⁻¹ C⁻¹ =
      threePointRatio A B C * threePointRatio B A (originOf hOI) :=
  threePointRatio_inv_field hA hB hC hBC

/-- For distinct points `B ≠ C` on `lineOI L hOI`, the three-point ratio map
`X ↦ threePointRatio X B C` is a bijection on `LinePoint P (lineOI L hOI)`. -/
theorem line_threePointRatio_bijective {O I : P} (hOI : O ≠ I)
    {B C : LinePoint P (lineOI L hOI)} (hBC : B ≠ C) :
    Function.Bijective (fun X : LinePoint P (lineOI L hOI) ↦ threePointRatio X B C) :=
  (threePointRatioEquiv hBC).bijective

/-- For distinct points `B ≠ C` on `lineOI L hOI`, the image `{threePointRatio X B C | X}`
forms a subfield of `LinePoint P (lineOI L hOI)` (equal to `⊤`). -/
noncomputable def line_threePointRatioSubfield {O I : P} (hOI : O ≠ I)
    {B C : LinePoint P (lineOI L hOI)} (hBC : B ≠ C) :
    Subfield (LinePoint P (lineOI L hOI)) :=
  threePointRatioSubfield hBC

/-- For distinct `B ≠ C`, `line_threePointRatioSubfield hOI hBC` equals `⊤`. -/
@[simp]
theorem line_threePointRatioSubfield_eq_top {O I : P} (hOI : O ≠ I)
    {B C : LinePoint P (lineOI L hOI)} (hBC : B ≠ C) :
    line_threePointRatioSubfield hOI hBC = ⊤ :=
  threePointRatioSubfield_eq_top hBC

end LineThreePointRatio

/-! ### Affine and projective cross-ratios on `LinePoint P (lineOI L hOI)` -/

section LineCrossRatio

variable {P L : Type*} [Membership P L] [Configuration.AffinePlane P L]
  [IsDesarguesianAffinePlane P L]

/-- Definitional expansion of the affine cross-ratio
`crossRatio A B C D = ((A - D)⁻¹ * (B - D)) * ((B - C)⁻¹ * (A - C))` on
`LinePoint P (lineOI L hOI)`. -/
theorem line_crossRatio_def {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    crossRatio A B C D = ((A - D)⁻¹ * (B - D)) * ((B - C)⁻¹ * (A - C)) :=
  rfl

/-- In a Pappian Desarguesian affine plane, `crossRatio` on `LinePoint P (lineOI L hOI)` agrees
with `altCrossRatio1`. -/
theorem line_crossRatio_eq_altCrossRatio1_of_pappian [IsPappianAffinePlane P L]
    {O I : P} (hOI : O ≠ I) (A B C D : LinePoint P (lineOI L hOI)) :
    crossRatio A B C D = altCrossRatio1 A B C D :=
  crossRatio_eq_altCrossRatio1_of_field A B C D

/-- In a Pappian Desarguesian affine plane, `crossRatio` on `LinePoint P (lineOI L hOI)` agrees
with `altCrossRatio2`. -/
theorem line_crossRatio_eq_altCrossRatio2_of_pappian [IsPappianAffinePlane P L]
    {O I : P} (hOI : O ≠ I) (A B C D : LinePoint P (lineOI L hOI)) :
    crossRatio A B C D = altCrossRatio2 A B C D :=
  crossRatio_eq_altCrossRatio2_of_field A B C D

/-- Evaluation of the projective cross-ratio `projCrossRatio` on the one-point completion
`OnePoint (LinePoint P (lineOI L hOI))` when each of the four slots is `∞`. -/
theorem line_projCrossRatio_infty {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    (projCrossRatio (∞ : OnePoint (LinePoint P (lineOI L hOI))) ↑B ↑C ↑D =
        @ite _ (B = C) (Classical.propDecidable _) ∞ ↑((B - D) * (B - C)⁻¹)) ∧
      (projCrossRatio (↑A : OnePoint (LinePoint P (lineOI L hOI))) ∞ ↑C ↑D =
        @ite _ (A = D) (Classical.propDecidable _) ∞ ↑((A - D)⁻¹ * (A - C))) ∧
      (projCrossRatio (↑A : OnePoint (LinePoint P (lineOI L hOI))) ↑B ∞ ↑D =
        @ite _ (A = D) (Classical.propDecidable _) ∞ ↑((A - D)⁻¹ * (B - D))) ∧
      (projCrossRatio (↑A : OnePoint (LinePoint P (lineOI L hOI))) ↑B ↑C ∞ =
        @ite _ (B = C) (Classical.propDecidable _) ∞ ↑((B - C)⁻¹ * (A - C))) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Factorization of `crossRatio A B C D` on `LinePoint P (lineOI L hOI)` as the geometric
product `threePointRatio B A D * threePointRatio A B C`. -/
theorem line_crossRatio_eq_mul_threePointRatio {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    crossRatio A B C D = threePointRatio B A D * threePointRatio A B C :=
  rfl

/-- Reduction of the projective cross-ratio on `OnePoint (LinePoint P (lineOI L hOI))` with an
argument at `∞` (in the second, third, or fourth position) to a three-point ratio. -/
theorem line_projCrossRatio_infty_eq_threePointRatio {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    (A ≠ D → projCrossRatio (↑A : OnePoint (LinePoint P (lineOI L hOI))) ∞ ↑C ↑D =
      ↑(threePointRatio C D A)) ∧
    (A ≠ D → projCrossRatio (↑A : OnePoint (LinePoint P (lineOI L hOI))) ↑B ∞ ↑D =
      ↑(threePointRatio B A D)) ∧
    (B ≠ C → projCrossRatio (↑A : OnePoint (LinePoint P (lineOI L hOI))) ↑B ↑C ∞ =
      ↑(threePointRatio A B C)) :=
  ⟨fun hAD ↦ projCrossRatio_infty_second_of_ne hAD C,
   fun hAD ↦ projCrossRatio_infty_third_of_ne hAD B,
   fun hBC ↦ projCrossRatio_infty_fourth_of_ne hBC A⟩

/-- When the first argument is `∞` and `B ≠ C` on `lineOI L hOI`, the projective cross-ratio
`projCrossRatio ∞ ↑B ↑C ↑D` equals `((threePointRatio C D B)⁻¹)` if and only if `B - D` and
`B - C` commute. -/
theorem line_projCrossRatio_infty_first_eq_inv_threePointRatio {O I : P} (hOI : O ≠ I)
    {B C D : LinePoint P (lineOI L hOI)} (hBC : B ≠ C) :
    projCrossRatio (∞ : OnePoint (LinePoint P (lineOI L hOI))) ↑B ↑C ↑D =
        (((threePointRatio C D B)⁻¹ : LinePoint P (lineOI L hOI)) :
          OnePoint (LinePoint P (lineOI L hOI))) ↔
      Commute (B - D) (B - C) :=
  projCrossRatio_infty_first_eq_inv_threePointRatio_iff hBC

/-- In a Pappian Desarguesian affine plane, when `B ≠ C` on `lineOI L hOI`,
`projCrossRatio ∞ ↑B ↑C ↑D = ((threePointRatio C D B)⁻¹)`. -/
theorem line_projCrossRatio_infty_first_eq_inv_threePointRatio_pappian
    [IsPappianAffinePlane P L] {O I : P} (hOI : O ≠ I)
    {B C D : LinePoint P (lineOI L hOI)} (hBC : B ≠ C) :
    projCrossRatio (∞ : OnePoint (LinePoint P (lineOI L hOI))) ↑B ↑C ↑D =
      (((threePointRatio C D B)⁻¹ : LinePoint P (lineOI L hOI)) :
        OnePoint (LinePoint P (lineOI L hOI))) :=
  projCrossRatio_infty_first_eq_inv_threePointRatio hBC (Commute.all _ _)

/-- Degenerate coincidence identities for the affine and projective cross-ratios on
`LinePoint P (lineOI L hOI)` when two of the four points coincide. -/
theorem line_crossRatio_degenerate {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    (A ≠ D → A ≠ C → crossRatio A A C D = unitOf hOI) ∧
    (crossRatio A B A D = originOf hOI) ∧
    (projCrossRatio (↑A : OnePoint (LinePoint P (lineOI L hOI))) ↑B ↑C ↑A = ∞) ∧
    (projCrossRatio (↑A : OnePoint (LinePoint P (lineOI L hOI))) ↑B ↑B ↑D = ∞) ∧
    (crossRatio A B C B = originOf hOI) ∧
    (A ≠ C → B ≠ C → crossRatio A B C C = unitOf hOI) :=
  ⟨fun hAD hAC ↦ crossRatio_self_first_second hAD hAC,
   crossRatio_self_first_third A B D,
   projCrossRatio_self_first_fourth A B C,
   projCrossRatio_self_second_third A B D,
   crossRatio_self_second_fourth A B C,
   fun hAC hBC ↦ crossRatio_self_third_fourth hAC hBC⟩

/-- Injectivity of `D ↦ crossRatio A B C D` on `LinePoint P (lineOI L hOI)` for distinct base
points `A, B, C` and `D, D' ≠ A`. -/
theorem line_crossRatio_right_injective {O I : P} (hOI : O ≠ I)
    {A B C D D' : LinePoint P (lineOI L hOI)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hAD : A ≠ D) (hAD' : A ≠ D')
    (h : crossRatio A B C D = crossRatio A B C D') :
    D = D' :=
  crossRatio_right_injective hAB hAC hBC hAD hAD' h

/-- Unique affine realization on `LinePoint P (lineOI L hOI)`: for distinct `A, B, C` on
`lineOI L hOI` and `R ∉ {originOf hOI, unitOf hOI, threePointRatio A B C}`, there exists a unique
`D : LinePoint P (lineOI L hOI)` distinct from `A, B, C` with `crossRatio A B C D = R`. -/
theorem line_existsUnique_crossRatio_eq {O I : P} (hOI : O ≠ I)
    {A B C R : LinePoint P (lineOI L hOI)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hR0 : R ≠ originOf hOI) (hR1 : R ≠ unitOf hOI) (hR : R ≠ threePointRatio A B C) :
    ∃! D : LinePoint P (lineOI L hOI),
      (D ≠ A ∧ D ≠ B ∧ D ≠ C) ∧ crossRatio A B C D = R :=
  existsUnique_crossRatio_eq hAB hAC hBC hR0 hR1 hR

/-- Unique projective realization on `OnePoint (LinePoint P (lineOI L hOI))`: for distinct
`A, B, C` on `lineOI L hOI` and `R ∉ {originOf hOI, unitOf hOI}`, there exists a unique
`d : OnePoint (LinePoint P (lineOI L hOI))` distinct from `↑A, ↑B, ↑C` with
`projCrossRatio ↑A ↑B ↑C d = ↑R`. -/
theorem line_existsUnique_projCrossRatio_eq {O I : P} (hOI : O ≠ I)
    {A B C R : LinePoint P (lineOI L hOI)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hR0 : R ≠ originOf hOI) (hR1 : R ≠ unitOf hOI) :
    ∃! d : OnePoint (LinePoint P (lineOI L hOI)),
      (d ≠ ↑A ∧ d ≠ ↑B ∧ d ≠ ↑C) ∧ projCrossRatio ↑A ↑B ↑C d = ↑R :=
  existsUnique_projCrossRatio_eq hAB hAC hBC hR0 hR1

/-- Negating all four points on `lineOI L hOI` preserves their cross-ratio:
`crossRatio (-A) (-B) (-C) (-D) = crossRatio A B C D`. -/
theorem line_crossRatio_neg {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    crossRatio (-A) (-B) (-C) (-D) = crossRatio A B C D :=
  crossRatio_neg A B C D

/-- Inverting the cross-ratio on `LinePoint P (lineOI L hOI)` swaps the last two points:
`(crossRatio A B C D)⁻¹ = crossRatio A B D C`. -/
theorem line_inv_crossRatio {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    (crossRatio A B C D)⁻¹ = crossRatio A B D C :=
  inv_crossRatio A B C D

/-- Difference-of-inverses formula for `crossRatio A B C D` on `LinePoint P (lineOI L hOI)` when
`A ≠ B`, `A ≠ C`, `A ≠ D`, and `B ≠ C`. -/
theorem line_crossRatio_eq_sub_inv {O I : P} (hOI : O ≠ I)
    {A B C D : LinePoint P (lineOI L hOI)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A B C D = ((A - B)⁻¹ - (A - D)⁻¹) * ((A - B)⁻¹ - (A - C)⁻¹)⁻¹ :=
  crossRatio_eq_sub_inv hAB hAC hAD hBC

/-- Complement identity `unitOf hOI - crossRatio A B C D = crossRatio A C B D` on
`LinePoint P (lineOI L hOI)` when `A ≠ B`, `A ≠ C`, `A ≠ D`, and `B ≠ C`. -/
theorem line_one_sub_crossRatio {O I : P} (hOI : O ≠ I)
    {A B C D : LinePoint P (lineOI L hOI)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) :
    unitOf hOI - crossRatio A B C D = crossRatio A C B D :=
  one_sub_crossRatio hAB hAC hAD hBC

/-- The three remaining anharmonic permutation identities for `crossRatio` on
`LinePoint P (lineOI L hOI)` for pairwise distinct points `A, B, C, D`. -/
theorem line_crossRatio_perms {O I : P} (hOI : O ≠ I)
    {A B C D : LinePoint P (lineOI L hOI)}
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) :
    crossRatio A D B C = unitOf hOI - (crossRatio A B C D)⁻¹ ∧
      crossRatio A C D B = (unitOf hOI - crossRatio A B C D)⁻¹ ∧
      crossRatio A D C B = (crossRatio A B C D - unitOf hOI)⁻¹ * crossRatio A B C D :=
  ⟨crossRatio_perm_a hAB hAC hAD hBD,
   crossRatio_perm_b hAB hAC hAD hBC,
   crossRatio_perm_c hAB hAC hAD hBC hBD hCD⟩

/-- For four points `A, B, C, D ≠ originOf hOI` on `lineOI L hOI` with `A ≠ D` and `B ≠ C`,
the cross-ratio of their geometric inverses is conjugate to `crossRatio A B C D` by `A`:
`crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ = A * crossRatio A B C D * A⁻¹`. -/
theorem line_crossRatio_inv {O I : P} (hOI : O ≠ I)
    {A B C D : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI)
    (hC : C ≠ originOf hOI) (hD : D ≠ originOf hOI)
    (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ = A * crossRatio A B C D * A⁻¹ :=
  crossRatio_inv hA hB hC hD hAD hBC

/-- For four points `A, B, C, D ≠ originOf hOI` on `lineOI L hOI` with `A ≠ D` and `B ≠ C`,
the cross-ratio of their geometric inverses lies in the conjugacy class
`conjugacySet (crossRatio A B C D)`. -/
theorem line_crossRatio_inv_mem_conjugacySet {O I : P} (hOI : O ≠ I)
    {A B C D : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI)
    (hC : C ≠ originOf hOI) (hD : D ≠ originOf hOI)
    (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ ∈ conjugacySet (crossRatio A B C D) :=
  crossRatio_inv_mem_conjugacySet hA hB hC hD hAD hBC

/-- When `A` lies in the center `Subfield.center (LinePoint P (lineOI L hOI))`, inverting four
points `A, B, C, D ≠ originOf hOI` with `A ≠ D` and `B ≠ C` preserves `crossRatio`. -/
theorem line_crossRatio_inv_eq_of_mem_center {O I : P} (hOI : O ≠ I)
    {A B C D : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI)
    (hC : C ≠ originOf hOI) (hD : D ≠ originOf hOI)
    (hAD : A ≠ D) (hBC : B ≠ C)
    (hA_center : A ∈ Subfield.center (LinePoint P (lineOI L hOI))) :
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ = crossRatio A B C D :=
  crossRatio_inv_eq_of_mem_center hA hB hC hD hAD hBC hA_center

/-- In a Pappian Desarguesian affine plane, inverting four points `A, B, C, D ≠ originOf hOI`
with `A ≠ D` and `B ≠ C` leaves `crossRatio` invariant. -/
theorem line_crossRatio_inv_eq_of_pappian [IsPappianAffinePlane P L]
    {O I : P} (hOI : O ≠ I)
    {A B C D : LinePoint P (lineOI L hOI)}
    (hA : A ≠ originOf hOI) (hB : B ≠ originOf hOI)
    (hC : C ≠ originOf hOI) (hD : D ≠ originOf hOI)
    (hAD : A ≠ D) (hBC : B ≠ C) :
    crossRatio A⁻¹ B⁻¹ C⁻¹ D⁻¹ = crossRatio A B C D :=
  crossRatio_inv_eq_of_field hA hB hC hD hAD hBC

/-- On `LinePoint P (lineOI L hOI)`, `crossRatio A B C D = crossRatio B A D C` holds if and
only if the three-point ratios `threePointRatio A B C` and `threePointRatio B A D` commute. -/
theorem line_crossRatio_eq_swap_pairs_iff {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    crossRatio A B C D = crossRatio B A D C ↔
      Commute (threePointRatio A B C) (threePointRatio B A D) :=
  crossRatio_eq_swap_pairs_iff A B C D

/-- On `LinePoint P (lineOI L hOI)`, `crossRatio A B C D ≠ crossRatio B A D C` holds if and
only if the three-point ratios `threePointRatio A B C` and `threePointRatio B A D` do not
commute. -/
theorem line_crossRatio_ne_swap_pairs_iff {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    crossRatio A B C D ≠ crossRatio B A D C ↔
      ¬ Commute (threePointRatio A B C) (threePointRatio B A D) :=
  crossRatio_ne_swap_pairs_iff A B C D

/-- On `LinePoint P (lineOI L hOI)`, if geometric multiplication is noncommutative, there exist
four pairwise distinct collinear points `A, B, C, D` with
`crossRatio A B C D ≠ crossRatio B A D C`. -/
theorem line_exists_crossRatio_ne_swap_pairs {O I : P} (hOI : O ≠ I)
    (hnc : ∃ x y : LinePoint P (lineOI L hOI), x * y ≠ y * x) :
    ∃ A B C D : LinePoint P (lineOI L hOI),
      List.Pairwise (· ≠ ·) [A, B, C, D] ∧ crossRatio A B C D ≠ crossRatio B A D C :=
  exists_crossRatio_ne_swap_pairs hnc

/-- In a Pappian Desarguesian affine plane, swapping both pairs preserves `crossRatio` on
`LinePoint P (lineOI L hOI)`: `crossRatio A B C D = crossRatio B A D C`. -/
theorem line_crossRatio_swap_pairs_of_pappian [IsPappianAffinePlane P L]
    {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI)) :
    crossRatio A B C D = crossRatio B A D C :=
  crossRatio_swap_pairs_of_field A B C D

/-- In a Desarguesian affine plane, `crossRatio A B C D = crossRatio B A D C` holds on
`LinePoint P (lineOI L hOI)` whenever `A, B, C, D` all lie in the center, either ratio
`threePointRatio A B C` or `threePointRatio B A D` lies in the center, or one of
`threePointRatio B A D`, `threePointRatio A B D` lies in the centralizer of `threePointRatio A B C`
(or vice versa). -/
theorem line_crossRatio_swap_pairs_of_center_or_centralizer {O I : P} (hOI : O ≠ I)
    (A B C D : LinePoint P (lineOI L hOI))
    (h : (A ∈ Subfield.center (LinePoint P (lineOI L hOI)) ∧
          B ∈ Subfield.center (LinePoint P (lineOI L hOI)) ∧
          C ∈ Subfield.center (LinePoint P (lineOI L hOI)) ∧
          D ∈ Subfield.center (LinePoint P (lineOI L hOI))) ∨
        threePointRatio A B C ∈ Subfield.center (LinePoint P (lineOI L hOI)) ∨
        threePointRatio B A D ∈ Subfield.center (LinePoint P (lineOI L hOI)) ∨
        threePointRatio B A D ∈
          Subfield.centralizer ({threePointRatio A B C} : Set (LinePoint P (lineOI L hOI))) ∨
        threePointRatio A B C ∈
          Subfield.centralizer ({threePointRatio B A D} : Set (LinePoint P (lineOI L hOI))) ∨
        threePointRatio A B D ∈
          Subfield.centralizer ({threePointRatio A B C} : Set (LinePoint P (lineOI L hOI))) ∨
        threePointRatio A B C ∈
          Subfield.centralizer ({threePointRatio A B D} : Set (LinePoint P (lineOI L hOI)))) :
    crossRatio A B C D = crossRatio B A D C := by
  rcases h with ⟨hA, hB, hC, hD⟩ | h1 | h2 | h3 | h4 | h5 | h6
  · exact crossRatio_swap_pairs_of_mem_center hA hB hC hD
  · exact crossRatio_swap_pairs_of_ratio_left_mem_center h1
  · exact crossRatio_swap_pairs_of_ratio_right_mem_center h2
  · exact crossRatio_swap_pairs_of_mem_centralizer h3
  · exact crossRatio_swap_pairs_of_mem_centralizer' h4
  · exact crossRatio_swap_pairs_of_mem_centralizer_first h5
  · exact crossRatio_swap_pairs_of_mem_centralizer_first' h6

end LineCrossRatio

end Papers.arxiv_2209_14241
