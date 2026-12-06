module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Advances in
   the Geometry of the Ratio of Linear Points in the Desargues Affine Plane Skew Field",
   arXiv:2208.12745 (v1), https://arxiv.org/abs/2208.12745. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import PaperLib.Combinatorics.Configuration.DesarguesCoordinatization
public import PaperLib.Combinatorics.Configuration.LeftAffinePlane

import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2208_12745.Defs
import Papers.arxiv_2208_12745.RatioThreePoints
import Papers.arxiv_2208_12745.RatioTwoPoints

/-!
# Linear-Point Ratios on the Skew Field of a Desarguesian Affine Line (`arXiv:2208.12745v1`)

Lifts the skew-field ratio theory of Sections 2.2, 2.3, 3.1, and 3.2 of Zaka and Peters
(`arXiv:2208.12745v1`, `Paper.1.Ratio.22.August.2022.tex`) directly onto the geometric line skew
field `AffinePlane.LinePoint (lineOf L hOI)` equipped with `lineZero`, `lineOne`, `lineAdd`, and
`lineMul` in any combinatorial Desarguesian affine plane `(P, L)` (`[AffinePlane P L]
[IsDesarguesian P L]`), together with standard Lean axioms quaternion and Pappian/characteristic-2
non-vacuity witnesses.

## Main declarations

- Section 2.2 & 2.3 on `ℓ^{OI}`: `Papers.arxiv_2208_12745.desarguesLineDivisionRing`,
  `Papers.arxiv_2208_12745.pappusLineField`,
  `Papers.arxiv_2208_12745.planeCenter`, `Papers.arxiv_2208_12745.planeCenter_subfield`,
  `Papers.arxiv_2208_12745.planeCentralizer`,
  `Papers.arxiv_2208_12745.planeConjClass`,
  `Papers.arxiv_2208_12745.planeConjClass_eq_singleton_of_mem_center`,
  `Papers.arxiv_2208_12745.leftAffine_quaternion_centralizer_noncomm`.
- Section 3.1 on `ℓ^{OI}`: `Papers.arxiv_2208_12745.planeRatio2`,
  `Papers.arxiv_2208_12745.planeRatio2_geom_eq_iff`,
  `Papers.arxiv_2208_12745.planeRatio2_unique`,
  `Papers.arxiv_2208_12745.leftAffine_quaternion_ratio2_ne_right`,
  `Papers.arxiv_2208_12745.planeRatio2_properties`,
  `Papers.arxiv_2208_12745.planeRatio2_inv`,
  `Papers.arxiv_2208_12745.planeRatio2_add_left`,
  `Papers.arxiv_2208_12745.planeRatio2_mul_left`,
  `Papers.arxiv_2208_12745.planeRatio2_mul_right`,
  `Papers.arxiv_2208_12745.planeRatio2_left_mul`,
  `Papers.arxiv_2208_12745.planeRatio2_eq_swap_iff`,
  `Papers.arxiv_2208_12745.planeRatio2_eq_swap_iff_of_charP_two`,
  `Papers.arxiv_2208_12745.planeRatio2Map_bijective`,
  `Papers.arxiv_2208_12745.planeRatio2AddSubgroup`,
  `Papers.arxiv_2208_12745.planeRatio2Set_not_mulGroup`,
  `Papers.arxiv_2208_12745.planeRatio2Map_mul_swap_inv_and_distrib`,
  `Papers.arxiv_2208_12745.planeRatio2Subfield`,
  `Papers.arxiv_2208_12745.planeRatio2Subfield_eq_top`.
- Section 3.2 on `ℓ^{OI}`: `Papers.arxiv_2208_12745.planeRatio3`,
  `Papers.arxiv_2208_12745.planeRatio3_geom_eq_iff`,
  `Papers.arxiv_2208_12745.planeRatio3_unique`,
  `Papers.arxiv_2208_12745.leftAffine_quaternion_ratio3_ne_right`,
  `Papers.arxiv_2208_12745.planeRatio3_neg`,
  `Papers.arxiv_2208_12745.planeRatio3_inv`,
  `Papers.arxiv_2208_12745.planeRatio3_properties`,
  `Papers.arxiv_2208_12745.planeRatio3_luneburg_eq`,
  `Papers.arxiv_2208_12745.planeRatio3_add_right_invariant`,
  `Papers.arxiv_2208_12745.planeRatio3_left_mul_invariant`,
  `Papers.arxiv_2208_12745.planeRatio3_inverses`,
  `Papers.arxiv_2208_12745.planeRatio3_inverses_pappian`,
  `Papers.arxiv_2208_12745.planeRatio3Map_linear_and_midpoint`,
  `Papers.arxiv_2208_12745.planeRatio3Map_bijective`,
  `Papers.arxiv_2208_12745.planeRatio3AddSubgroup`,
  `Papers.arxiv_2208_12745.planeRatio3Set_not_mulGroup`,
  `Papers.arxiv_2208_12745.planeRatio3Map_mul_swap_inv_and_distrib`,
  `Papers.arxiv_2208_12745.planeRatio3Subfield`,
  `Papers.arxiv_2208_12745.planeRatio3Subfield_eq_top`.
- Joint non-vacuity: `Papers.arxiv_2208_12745.desarguesPlaneRatios_nonvacuity`.

## Source correspondence

- `Paper.1.Ratio.22.August.2022.tex` Sections 2.2–2.3 and 3.1–3.2 (L163–1155), Figures
  2 (`ratio2point.png`) and 3 (`ratio3points1.png`).

## Formalization Notes

See `README.md#formalization-notes` and `RatioTwoPoints.lean` / `RatioThreePoints.lean` for
the Section 3.1–3.2 local repairs transferred onto `AffinePlane.LinePoint (lineOf L hOI)`.
-/

public section

namespace Papers.arxiv_2208_12745

open Configuration

section DesarguesLineCoordinatizationAndCenter

/-- Section 2.2 (L198): `(LinePoint (lineOf L hOI), lineZero, lineOne, lineAdd, lineMul)` in
any Desarguesian affine plane carries a `DivisionRing` structure. -/
@[expose, instance_reducible]
noncomputable def desarguesLineDivisionRing {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    DivisionRing (AffinePlane.LinePoint (lineOf L hOI)) :=
  desarguesDivisionRing hOI hB₁

/-- Section 2.2 (L198): in a Pappian Desarguesian affine plane, the line skew field is a
commutative `Field`. -/
@[expose, instance_reducible]
noncomputable def pappusLineField {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] [IsPappian P L] {O I B₁ : P} (hOI : O ≠ I)
    (hB₁ : B₁ ∉ lineOf L hOI) :
    Field (AffinePlane.LinePoint (lineOf L hOI)) :=
  pappusField hOI hB₁

/-- Center `z[ℓ^{OI}]` of the Desargues line skew field `LinePoint (lineOf L hOI)`
(Section 2.3, L205). -/
noncomputable def planeCenter {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    Subfield (AffinePlane.LinePoint (lineOf L hOI)) :=
  @skewCenter _ (desarguesDivisionRing hOI hB₁)

/-- Membership in `planeCenter` characterizes points commuting with every point on `ℓ^{OI}`. -/
lemma mem_planeCenter_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {z : AffinePlane.LinePoint (lineOf L hOI)} :
    z ∈ planeCenter hOI hB₁ ↔
      ∀ a : AffinePlane.LinePoint (lineOf L hOI),
        AffinePlane.lineMul hOI hB₁ a z = AffinePlane.lineMul hOI hB₁ z a := by
  let _ := desarguesDivisionRing hOI hB₁
  change z ∈ skewCenter _ ↔ _
  simp only [mem_skewCenter_iff, ← desarguesDivisionRing_mul hOI hB₁]

/-- Proposition 1 (Section 2.3, L209): `planeCenter` is a commutative subfield of the Desargues
line skew field, containing `lineZero` and `lineOne` and closed under `lineAdd`, `lineMul`,
subtraction, and nonzero inverses. -/
theorem planeCenter_subfield {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    AffinePlane.lineZero L hOI ∈ planeCenter hOI hB₁ ∧
      AffinePlane.lineOne L hOI ∈ planeCenter hOI hB₁ ∧
      (∀ a b, a ∈ planeCenter hOI hB₁ → b ∈ planeCenter hOI hB₁ →
        AffinePlane.lineAdd hOI hB₁ a b ∈ planeCenter hOI hB₁ ∧
        AffinePlane.lineMul hOI hB₁ a b ∈ planeCenter hOI hB₁ ∧
        a - b ∈ planeCenter hOI hB₁) ∧
      (∀ a, a ∈ planeCenter hOI hB₁ → a⁻¹ ∈ planeCenter hOI hB₁) ∧
      (∀ a b, a ∈ planeCenter hOI hB₁ → b ∈ planeCenter hOI hB₁ →
        AffinePlane.lineMul hOI hB₁ a b = AffinePlane.lineMul hOI hB₁ b a) := by
  let _ := desarguesDivisionRing hOI hB₁
  refine ⟨skewCenter_zero_mem _, skewCenter_one_mem _, ?_, ?_, ?_⟩
  · intro a b ha hb
    refine ⟨?_, ?_, ?_⟩
    · rw [← desarguesDivisionRing_add hOI hB₁]; exact (planeCenter hOI hB₁).add_mem ha hb
    · rw [← desarguesDivisionRing_mul hOI hB₁]; exact (planeCenter hOI hB₁).mul_mem ha hb
    · exact (planeCenter hOI hB₁).sub_mem ha hb
  · intro a ha
    exact (planeCenter hOI hB₁).inv_mem ha
  · intro a b ha hb
    rw [← desarguesDivisionRing_mul hOI hB₁, ← desarguesDivisionRing_mul hOI hB₁]
    exact mem_skewCenter_iff.mp hb a

/-- Centralizer `z_{ℓ^{OI}}(p)` in the Desargues line skew field (Section 2.3, L232). -/
noncomputable def planeCentralizer {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (p : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := desarguesDivisionRing hOI hB₁
    Subfield (AffinePlane.LinePoint (lineOf L hOI)) :=
  @skewCentralizer _ (desarguesDivisionRing hOI hB₁) p

/-- Membership in `planeCentralizer` characterizes points commuting with `p` under `lineMul`. -/
lemma mem_planeCentralizer_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {p k : AffinePlane.LinePoint (lineOf L hOI)} :
    k ∈ planeCentralizer hOI hB₁ p ↔
      AffinePlane.lineMul hOI hB₁ p k = AffinePlane.lineMul hOI hB₁ k p := by
  let _ := desarguesDivisionRing hOI hB₁
  change k ∈ skewCentralizer _ p ↔ _
  simp only [mem_skewCentralizer_iff, ← desarguesDivisionRing_mul hOI hB₁]

/-- Conjugacy class `[p_{ℓ^{OI}}]` in the Desargues line skew field (Section 2.3, L238). -/
noncomputable def planeConjClass {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (p : AffinePlane.LinePoint (lineOf L hOI)) :
    Set (AffinePlane.LinePoint (lineOf L hOI)) :=
  @conjClass _ (desarguesDivisionRing hOI hB₁) p

/-- Section 2.3 (L242): central elements have singleton conjugacy classes in `ℓ^{OI}`. -/
theorem planeConjClass_eq_singleton_of_mem_center {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {p : AffinePlane.LinePoint (lineOf L hOI)} (hp : p ∈ planeCenter hOI hB₁) :
    let _ := desarguesDivisionRing hOI hB₁
    (∀ q, q ≠ AffinePlane.lineZero L hOI → q⁻¹ * p * q = p) ∧
      planeConjClass hOI hB₁ p = {p} := by
  let _ := desarguesDivisionRing hOI hB₁
  exact conjClass_eq_singleton_of_mem_skewCenter hp

private lemma quaternion_xAxis_b1_notMem :
    ((0 : Quaternion ℝ), (1 : Quaternion ℝ)) ∉
      lineOf (LeftAffineLine (Quaternion ℝ)) (xAxisO_ne_xAxisI (Quaternion ℝ)) := by
  rw [mem_xAxis_iff]; simp

/-- Standard Lean axioms witness (Section 2.3, L236): on the `x`-axis of the quaternion
left-affine plane `(Quaternion ℝ × Quaternion ℝ, LeftAffineLine (Quaternion ℝ))`, the centralizer
of `I` contains elements `a, b` with `lineMul a b ≠ lineMul b a`. -/
theorem leftAffine_quaternion_centralizer_noncomm :
    ∃ (B₁ : Quaternion ℝ × Quaternion ℝ)
      (hB₁ : B₁ ∉ lineOf (LeftAffineLine (Quaternion ℝ)) (xAxisO_ne_xAxisI (Quaternion ℝ)))
      (a b : AffinePlane.LinePoint
        (lineOf (LeftAffineLine (Quaternion ℝ)) (xAxisO_ne_xAxisI (Quaternion ℝ)))),
      (AffinePlane.lineMul (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁
          (AffinePlane.lineOne (LeftAffineLine (Quaternion ℝ))
            (xAxisO_ne_xAxisI (Quaternion ℝ))) a =
        AffinePlane.lineMul (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁ a
          (AffinePlane.lineOne (LeftAffineLine (Quaternion ℝ))
            (xAxisO_ne_xAxisI (Quaternion ℝ)))) ∧
      (AffinePlane.lineMul (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁
          (AffinePlane.lineOne (LeftAffineLine (Quaternion ℝ))
            (xAxisO_ne_xAxisI (Quaternion ℝ))) b =
        AffinePlane.lineMul (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁ b
          (AffinePlane.lineOne (LeftAffineLine (Quaternion ℝ))
            (xAxisO_ne_xAxisI (Quaternion ℝ)))) ∧
      AffinePlane.lineMul (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁ a b ≠
        AffinePlane.lineMul (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁ b a := by
  let hOI := xAxisO_ne_xAxisI (Quaternion ℝ)
  let hB₁ := quaternion_xAxis_b1_notMem
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let a0 := LeftAffineLine.xAxisEquiv (Quaternion ℝ) qi
  let b0 := LeftAffineLine.xAxisEquiv (Quaternion ℝ) qj
  refine ⟨(0, 1), hB₁, a0, b0, ?_, ?_, ?_⟩
  · rw [LeftAffineLine.lineOne_xAxis (Quaternion ℝ), LeftAffineLine.lineMul_xAxis,
      LeftAffineLine.lineMul_xAxis]
    simp
  · rw [LeftAffineLine.lineOne_xAxis (Quaternion ℝ), LeftAffineLine.lineMul_xAxis,
      LeftAffineLine.lineMul_xAxis]
    simp
  · intro hmul
    rw [LeftAffineLine.lineMul_xAxis, LeftAffineLine.lineMul_xAxis] at hmul
    have hq := (LeftAffineLine.xAxisEquiv (Quaternion ℝ)).injective hmul
    have hk := congrArg QuaternionAlgebra.imK hq
    norm_num [qi, qj] at hk

end DesarguesLineCoordinatizationAndCenter

section Section31OnDesarguesLine

/-- Geometric 2-point ratio `r(A : B) = B⁻¹ * A` on a line `ℓ^{OI}` of a Desarguesian affine
plane (Definition 2, L264). -/
noncomputable def planeRatio2 {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.LinePoint (lineOf L hOI) :=
  @ratio2 _ (desarguesDivisionRing hOI hB₁) A B

/-- Geometric 2-point ratio map `r_B(X) = planeRatio2 X B` on `ℓ^{OI}` (L404). -/
noncomputable def planeRatio2Map {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B X : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.LinePoint (lineOf L hOI) :=
  planeRatio2 hOI hB₁ X B

/-- Ratio image set `R₂ = {r_B(X) | X ∈ ℓ^{OI}}` (L444). -/
noncomputable def planeRatio2Set {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B : AffinePlane.LinePoint (lineOf L hOI)) :
    Set (AffinePlane.LinePoint (lineOf L hOI)) :=
  Set.range (planeRatio2Map hOI hB₁ B)

private lemma planeRatio2Map_eq_ratio2Map {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B X : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio2Map hOI hB₁ B X = ratio2Map B X := by
  let _ := desarguesDivisionRing hOI hB₁
  exact (ratio2Map_apply B X).symm

private lemma planeRatio2Set_eq_ratio2Set {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio2Set hOI hB₁ B = ratio2Set B := by
  let _ := desarguesDivisionRing hOI hB₁
  ext r
  simp only [planeRatio2Set, Set.mem_range, mem_ratio2Set_iff, planeRatio2Map, planeRatio2]

/-- Geometric characterizing equation `B · R = A` in `(LinePoint, lineMul)` for
`R = planeRatio2 A B` (Definition 2, L274, Fig. 2 `ratio2point.png`). -/
theorem planeRatio2_geom_eq_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B R : AffinePlane.LinePoint (lineOf L hOI)} (hB : B ≠ AffinePlane.lineZero L hOI) :
    planeRatio2 hOI hB₁ A B = R ↔ AffinePlane.lineMul hOI hB₁ B R = A := by
  let _ := desarguesDivisionRing hOI hB₁
  rw [← desarguesDivisionRing_mul hOI hB₁]
  change ratio2 A B = R ↔ B * R = A
  rw [ratio2_eq_iff hB, eq_comm]

/-- Uniqueness on `ℓ^{OI}` (L274): for `B ≠ O` and `R ∈ ℓ^{OI}`, there exists a unique `A ∈ ℓ^{OI}`
with `planeRatio2 A B = R`. -/
theorem planeRatio2_unique {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B R : AffinePlane.LinePoint (lineOf L hOI)} (hB : B ≠ AffinePlane.lineZero L hOI) :
    ∃! A : AffinePlane.LinePoint (lineOf L hOI), planeRatio2 hOI hB₁ A B = R := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio2_unique hB

/-- Standard Lean axioms witness for Remark 1 (L283) on the geometric line `ℓ^{OI}` of the
quaternion left-affine plane (using `LeftAffineLine.isSkewFieldOps_xAxis`). -/
theorem leftAffine_quaternion_ratio2_ne_right :
    ∃ (B₁ : Quaternion ℝ × Quaternion ℝ)
      (hB₁ : B₁ ∉ lineOf (LeftAffineLine (Quaternion ℝ)) (xAxisO_ne_xAxisI (Quaternion ℝ))),
      let _ := (LeftAffineLine.isSkewFieldOps_xAxis (Quaternion ℝ) hB₁).toDivisionRing
        (AffinePlane.lineZero_ne_lineOne (xAxisO_ne_xAxisI (Quaternion ℝ)))
      ∃ A B : AffinePlane.LinePoint
          (lineOf (LeftAffineLine (Quaternion ℝ)) (xAxisO_ne_xAxisI (Quaternion ℝ))),
        B ≠ AffinePlane.lineZero _ _ ∧ B⁻¹ * A ≠ A * B⁻¹ := by
  let hOI := xAxisO_ne_xAxisI (Quaternion ℝ)
  let hB₁ := quaternion_xAxis_b1_notMem
  refine ⟨(0, 1), hB₁, ?_⟩
  let _ := (LeftAffineLine.isSkewFieldOps_xAxis (Quaternion ℝ) hB₁).toDivisionRing
    (AffinePlane.lineZero_ne_lineOne hOI)
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  let e := LeftAffineLine.xAxisEquiv (Quaternion ℝ)
  have he_mul : ∀ x y : Quaternion ℝ, e x * e y = e (x * y) := fun x y ↦ by
    change AffinePlane.lineMul hOI hB₁ (e x) (e y) = e (x * y)
    rw [LeftAffineLine.lineMul_xAxis]
  have he_inv : ∀ x : Quaternion ℝ, x ≠ 0 → (e x)⁻¹ = e x⁻¹ := fun x hx ↦ by
    have hmul : e x * e x⁻¹ = 1 := by
      rw [he_mul, mul_inv_cancel₀ hx]
      exact (LeftAffineLine.lineOne_xAxis (Quaternion ℝ)).symm
    exact inv_eq_of_mul_eq_one_right hmul
  have hqj0 : qj ≠ 0 := fun h ↦ by
    have := congrArg QuaternionAlgebra.imJ h
    norm_num [qj] at this
  have hqj_inv : qj⁻¹ = -qj := inv_eq_of_mul_eq_one_right (by ext <;> norm_num [qj])
  refine ⟨e qi, e qj, ?_, ?_⟩
  · intro h
    rw [LeftAffineLine.lineZero_xAxis (Quaternion ℝ)] at h
    have h0 := (LeftAffineLine.xAxisEquiv (Quaternion ℝ)).injective h
    have := congrArg QuaternionAlgebra.imJ h0
    norm_num [qj] at this
  · rw [he_inv qj hqj0, hqj_inv, he_mul, he_mul]
    intro h
    have hq := (LeftAffineLine.xAxisEquiv (Quaternion ℝ)).injective h
    have hk := congrArg QuaternionAlgebra.imK hq
    norm_num [qi, qj] at hk

/-- Properties 1 (L291–299) on `ℓ^{OI}` (with sharp repairs at L297 and L298). -/
theorem planeRatio2_properties {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    (∀ A, A ≠ AffinePlane.lineZero L hOI → planeRatio2 hOI hB₁ A A = AffinePlane.lineOne L hOI) ∧
      (∀ B, B ≠ AffinePlane.lineZero L hOI →
        planeRatio2 hOI hB₁ (AffinePlane.lineZero L hOI) B = AffinePlane.lineZero L hOI) ∧
      (∀ B, B ≠ AffinePlane.lineZero L hOI →
        planeRatio2 hOI hB₁ (AffinePlane.lineOne L hOI) B = B⁻¹) ∧
      (∀ B, B ≠ AffinePlane.lineZero L hOI → B ≠ AffinePlane.lineOne L hOI →
        planeRatio2 hOI hB₁ (AffinePlane.lineOne L hOI) B ≠ AffinePlane.lineOne L hOI) ∧
      (∀ A, A ≠ AffinePlane.lineZero L hOI →
        ¬ ∃ R, AffinePlane.lineMul hOI hB₁ (AffinePlane.lineZero L hOI) R = A) := by
  let _ := desarguesDivisionRing hOI hB₁
  refine ⟨fun _ hA ↦ ratio2_self hA, fun _ hB ↦ ratio2_zero_left hB,
    fun _ hB ↦ ratio2_one_left hB, fun _ hB0 hB1 ↦ ratio2_one_left_ne_one hB0 hB1, ?_⟩
  intro A hA ⟨R, hR⟩
  rw [← desarguesDivisionRing_mul hOI hB₁, ← desarguesDivisionRing_zero hOI hB₁, zero_mul] at hR
  exact hA hR.symm

/-- Theorem 1 (L303) on `ℓ^{OI}`: `(planeRatio2 A B)⁻¹ = planeRatio2 B A` for `A, B ≠ O`. -/
theorem planeRatio2_inv {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B : AffinePlane.LinePoint (lineOf L hOI)}
    (hA : A ≠ AffinePlane.lineZero L hOI) (hB : B ≠ AffinePlane.lineZero L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    (planeRatio2 hOI hB₁ A B)⁻¹ = planeRatio2 hOI hB₁ B A := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio2_inv hA hB

/-- Theorem 2 (L322) on `ℓ^{OI}`: for `C ≠ O`, `r(A + B : C) = r(A : C) + r(B : C)`. -/
theorem planeRatio2_add_left {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI)) (hC : C ≠ AffinePlane.lineZero L hOI) :
    planeRatio2 hOI hB₁ (AffinePlane.lineAdd hOI hB₁ A B) C =
      AffinePlane.lineAdd hOI hB₁ (planeRatio2 hOI hB₁ A C) (planeRatio2 hOI hB₁ B C) := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio2_add_left A B C hC

/-- Theorem 3(1) (L341) on `ℓ^{OI}`: for `C ≠ O`, `r(A · B : C) = r(A : C) · B`. -/
theorem planeRatio2_mul_left {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI)) (hC : C ≠ AffinePlane.lineZero L hOI) :
    planeRatio2 hOI hB₁ (AffinePlane.lineMul hOI hB₁ A B) C =
      AffinePlane.lineMul hOI hB₁ (planeRatio2 hOI hB₁ A C) B := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio2_mul_left A B C hC

/-- Sharp repair of Theorem 3(2) (L345) on `ℓ^{OI}`: for `B ≠ O` and `C ≠ O`,
`r(A : B · C) = C⁻¹ · r(A : B)`. -/
theorem planeRatio2_mul_right {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI))
    (hB : B ≠ AffinePlane.lineZero L hOI) (hC : C ≠ AffinePlane.lineZero L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio2 hOI hB₁ A (AffinePlane.lineMul hOI hB₁ B C) =
      AffinePlane.lineMul hOI hB₁ C⁻¹ (planeRatio2 hOI hB₁ A B) := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio2_mul_right A B C hB hC

/-- Left-dilation invariance (Section 3 introduction) on `ℓ^{OI}`: for `k ≠ O` and `B ≠ O`,
`r(k · A : k · B) = r(A : B)`. -/
theorem planeRatio2_left_mul {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {k : AffinePlane.LinePoint (lineOf L hOI)} (hk : k ≠ AffinePlane.lineZero L hOI)
    (A B : AffinePlane.LinePoint (lineOf L hOI)) (hB : B ≠ AffinePlane.lineZero L hOI) :
    planeRatio2 hOI hB₁ (AffinePlane.lineMul hOI hB₁ k A) (AffinePlane.lineMul hOI hB₁ k B) =
      planeRatio2 hOI hB₁ A B := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio2_left_mul hk A B hB

/-- Sharp repair of Theorem 4 (L373) on `ℓ^{OI}`: `r(A : B) = r(B : A) ↔ A = B ∨ A = -B`. -/
theorem planeRatio2_eq_swap_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B : AffinePlane.LinePoint (lineOf L hOI)}
    (hA : A ≠ AffinePlane.lineZero L hOI) (hB : B ≠ AffinePlane.lineZero L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio2 hOI hB₁ A B = planeRatio2 hOI hB₁ B A ↔ A = B ∨ A = -B := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio2_eq_swap_iff hA hB

/-- Characteristic-`2` form of Theorem 4 (L373) on `ℓ^{OI}`. -/
theorem planeRatio2_eq_swap_iff_of_charP_two {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (hchar : AffinePlane.lineAdd hOI hB₁ (AffinePlane.lineOne L hOI)
      (AffinePlane.lineOne L hOI) = AffinePlane.lineZero L hOI)
    {A B : AffinePlane.LinePoint (lineOf L hOI)}
    (hA : A ≠ AffinePlane.lineZero L hOI) (hB : B ≠ AffinePlane.lineZero L hOI) :
    planeRatio2 hOI hB₁ A B = planeRatio2 hOI hB₁ B A ↔ A = B := by
  let _ := desarguesDivisionRing hOI hB₁
  have h2 : (2 : AffinePlane.LinePoint (lineOf L hOI)) = 0 := by
    rw [← one_add_one_eq_two, desarguesDivisionRing_add, desarguesDivisionRing_one, hchar,
      desarguesDivisionRing_zero]
  have hiff := planeRatio2_eq_swap_iff hOI hB₁ hA hB
  dsimp only at hiff
  rw [hiff]
  constructor
  · rintro (rfl | rfl)
    · rfl
    · have hadd : B + B = 0 := by
        calc B + B = 2 * B := (two_mul B).symm
          _ = 0 := by rw [h2, zero_mul]
      exact neg_eq_iff_add_eq_zero.mpr hadd
  · exact fun h ↦ Or.inl h

/-- Theorem 5 (L411) on `ℓ^{OI}`: `r_B : ℓ^{OI} → ℓ^{OI}` is bijective for `B ≠ O`. -/
theorem planeRatio2Map_bijective {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B : AffinePlane.LinePoint (lineOf L hOI)} (hB : B ≠ AffinePlane.lineZero L hOI) :
    Function.Bijective (planeRatio2Map hOI hB₁ B) := by
  let _ := desarguesDivisionRing hOI hB₁
  have hfn : planeRatio2Map hOI hB₁ B = ratio2Map B :=
    funext fun X ↦ planeRatio2Map_eq_ratio2Map hOI hB₁ B X
  rw [hfn]
  exact ratio2Map_bijective hB

/-- Theorem 6 (L448) on `ℓ^{OI}`: for `B ≠ O`, `R₂` is an additive abelian subgroup under
`lineAdd`. -/
noncomputable def planeRatio2AddSubgroup {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B : AffinePlane.LinePoint (lineOf L hOI)} (hB : B ≠ AffinePlane.lineZero L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    AddSubgroup (AffinePlane.LinePoint (lineOf L hOI)) :=
  @ratio2AddSubgroup _ (desarguesDivisionRing hOI hB₁) B hB

/-- Membership in `planeRatio2AddSubgroup` agrees with `planeRatio2Set`. -/
lemma mem_planeRatio2AddSubgroup_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B : AffinePlane.LinePoint (lineOf L hOI)} (hB : B ≠ AffinePlane.lineZero L hOI)
    {r : AffinePlane.LinePoint (lineOf L hOI)} :
    let _ := desarguesDivisionRing hOI hB₁
    r ∈ planeRatio2AddSubgroup hOI hB₁ hB ↔ r ∈ planeRatio2Set hOI hB₁ B := by
  let _ := desarguesDivisionRing hOI hB₁
  rw [planeRatio2Set_eq_ratio2Set hOI hB₁ B]
  exact mem_ratio2AddSubgroup_iff hB

/-- Disproof of Theorem 7 (L508) on `ℓ^{OI}`: for `B ≠ O`, `O ∈ R₂` lacks a
multiplicative inverse. -/
theorem planeRatio2Set_not_mulGroup {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B : AffinePlane.LinePoint (lineOf L hOI)} (hB : B ≠ AffinePlane.lineZero L hOI) :
    AffinePlane.lineZero L hOI ∈ planeRatio2Set hOI hB₁ B ∧
      ¬ ∃ Y, AffinePlane.lineMul hOI hB₁ (AffinePlane.lineZero L hOI) Y =
        AffinePlane.lineOne L hOI := by
  let _ := desarguesDivisionRing hOI hB₁
  refine ⟨⟨AffinePlane.lineZero L hOI, ratio2_zero_left hB⟩, fun ⟨Y, hY⟩ ↦ ?_⟩
  rw [← desarguesDivisionRing_mul hOI hB₁, ← desarguesDivisionRing_zero hOI hB₁,
    ← desarguesDivisionRing_one hOI hB₁, zero_mul] at hY
  exact zero_ne_one hY

/-- Sharp repair of Theorem 7 (L508) on `R₂ \ {O}` and Theorem 8 (L544)
on `ℓ^{OI}`: nonzero elements of `R₂` have inverse `r_X(B)` and satisfy distributivity. -/
theorem planeRatio2Map_mul_swap_inv_and_distrib {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B X : AffinePlane.LinePoint (lineOf L hOI)}
    (hB : B ≠ AffinePlane.lineZero L hOI) (hX : X ≠ AffinePlane.lineZero L hOI) :
    (planeRatio2Map hOI hB₁ B X ∈ planeRatio2Set hOI hB₁ B \ {AffinePlane.lineZero L hOI} ∧
      planeRatio2Map hOI hB₁ X B ∈ planeRatio2Set hOI hB₁ B \ {AffinePlane.lineZero L hOI} ∧
      AffinePlane.lineMul hOI hB₁ (planeRatio2Map hOI hB₁ B X) (planeRatio2Map hOI hB₁ X B) =
        AffinePlane.lineOne L hOI ∧
      AffinePlane.lineMul hOI hB₁ (planeRatio2Map hOI hB₁ X B) (planeRatio2Map hOI hB₁ B X) =
        AffinePlane.lineOne L hOI) ∧
    (∀ U V W : AffinePlane.LinePoint (lineOf L hOI),
      AffinePlane.lineMul hOI hB₁ (planeRatio2Map hOI hB₁ B U)
          (AffinePlane.lineAdd hOI hB₁ (planeRatio2Map hOI hB₁ B V)
            (planeRatio2Map hOI hB₁ B W)) =
        AffinePlane.lineAdd hOI hB₁
          (AffinePlane.lineMul hOI hB₁ (planeRatio2Map hOI hB₁ B U) (planeRatio2Map hOI hB₁ B V))
          (AffinePlane.lineMul hOI hB₁ (planeRatio2Map hOI hB₁ B U) (planeRatio2Map hOI hB₁ B W)) ∧
      AffinePlane.lineMul hOI hB₁
          (AffinePlane.lineAdd hOI hB₁ (planeRatio2Map hOI hB₁ B U) (planeRatio2Map hOI hB₁ B V))
          (planeRatio2Map hOI hB₁ B W) =
        AffinePlane.lineAdd hOI hB₁
          (AffinePlane.lineMul hOI hB₁ (planeRatio2Map hOI hB₁ B U) (planeRatio2Map hOI hB₁ B W))
          (AffinePlane.lineMul hOI hB₁ (planeRatio2Map hOI hB₁ B V)
            (planeRatio2Map hOI hB₁ B W))) := by
  let _ := desarguesDivisionRing hOI hB₁
  have hmap : ∀ Y Z, planeRatio2Map hOI hB₁ Y Z = ratio2Map Y Z :=
    fun Y Z ↦ planeRatio2Map_eq_ratio2Map hOI hB₁ Y Z
  simp only [planeRatio2Set_eq_ratio2Set hOI hB₁ B, hmap,
    ← desarguesDivisionRing_zero hOI hB₁, ← desarguesDivisionRing_one hOI hB₁,
    ← desarguesDivisionRing_add hOI hB₁, ← desarguesDivisionRing_mul hOI hB₁]
  exact ⟨ratio2Map_mul_swap_inv hB hX,
    fun U V W ↦ ⟨ratio2Map_left_distrib hB U V W, ratio2Map_right_distrib hB U V W⟩⟩

/-- Theorem 9 (L561) on `ℓ^{OI}`: for `B ≠ O`, `R₂` is a sub-skew-field (`Subfield`) equal to `⊤`
of the Desargues line skew field `ℓ^{OI}` (and commutative when `[IsPappian P L]`). -/
noncomputable def planeRatio2Subfield {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B : AffinePlane.LinePoint (lineOf L hOI)} (hB : B ≠ AffinePlane.lineZero L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    Subfield (AffinePlane.LinePoint (lineOf L hOI)) :=
  @ratio2Subfield _ (desarguesDivisionRing hOI hB₁) B hB

/-- Equality `planeRatio2Subfield hOI hB₁ hB = ⊤` on `ℓ^{OI}` (Theorem 9, L561). -/
theorem planeRatio2Subfield_eq_top {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B : AffinePlane.LinePoint (lineOf L hOI)} (hB : B ≠ AffinePlane.lineZero L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio2Subfield hOI hB₁ hB = ⊤ := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio2Subfield_eq_top hB

end Section31OnDesarguesLine

section Section32OnDesarguesLine

/-- Geometric 3-point ratio `r(A, B; C) = (B - C)⁻¹ * (A - C)` on `ℓ^{OI}` of a Desarguesian
affine plane (Definition 3, L595). -/
noncomputable def planeRatio3 {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.LinePoint (lineOf L hOI) :=
  @ratio3 _ (desarguesDivisionRing hOI hB₁) A B C

/-- Definitional unfolding of `planeRatio3`. -/
lemma planeRatio3_def {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio3 hOI hB₁ A B C = (B - C)⁻¹ * (A - C) := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio3_def A B C

/-- Geometric 3-point ratio map `r_{BC}(X) = planeRatio3 X B C` on `ℓ^{OI}` (L783). -/
noncomputable def planeRatio3Map {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B C X : AffinePlane.LinePoint (lineOf L hOI)) :
    AffinePlane.LinePoint (lineOf L hOI) :=
  planeRatio3 hOI hB₁ X B C

/-- Ratio image set `R₃ = {r_{BC}(X) | X ∈ ℓ^{OI}}` (L979). -/
noncomputable def planeRatio3Set {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B C : AffinePlane.LinePoint (lineOf L hOI)) :
    Set (AffinePlane.LinePoint (lineOf L hOI)) :=
  Set.range (planeRatio3Map hOI hB₁ B C)

private lemma planeRatio3Map_eq_ratio3Map {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B C X : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio3Map hOI hB₁ B C X = ratio3Map B C X := by
  let _ := desarguesDivisionRing hOI hB₁
  exact (ratio3Map_apply B C X).symm

private lemma planeRatio3Set_eq_ratio3Set {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (B C : AffinePlane.LinePoint (lineOf L hOI)) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio3Set hOI hB₁ B C = ratio3Set B C := by
  let _ := desarguesDivisionRing hOI hB₁
  ext r
  simp only [planeRatio3Set, Set.mem_range, mem_ratio3Set_iff, planeRatio3Map, planeRatio3]

/-- Geometric characterizing equation `(B - C) · R = A - C` in `(LinePoint, lineMul)` and
Lüneburg form `A = B · R + C · (I - R)` on `ℓ^{OI}` (L598, L703, Fig. 3 `ratio3points1.png`). -/
theorem planeRatio3_geom_eq_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B C R : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C) :
    let _ := desarguesDivisionRing hOI hB₁
    (planeRatio3 hOI hB₁ A B C = R ↔ AffinePlane.lineMul hOI hB₁ (B - C) R = A - C) ∧
      (AffinePlane.lineMul hOI hB₁ (B - C) R = A - C ↔
        A = AffinePlane.lineAdd hOI hB₁ (AffinePlane.lineMul hOI hB₁ B R)
          (AffinePlane.lineMul hOI hB₁ C (AffinePlane.lineOne L hOI - R))) := by
  let _ := desarguesDivisionRing hOI hB₁
  simp only [← desarguesDivisionRing_one hOI hB₁, ← desarguesDivisionRing_add hOI hB₁,
    ← desarguesDivisionRing_mul hOI hB₁]
  refine ⟨?_, ratio3_luneburg_iff A B C R⟩
  change ratio3 A B C = R ↔ (B - C) * R = A - C
  rw [ratio3_eq_iff hBC]
  constructor
  · rintro rfl; exact (add_sub_cancel_right ((B - C) * R) C).symm
  · intro h; calc A = (A - C) + C := (sub_add_cancel A C).symm
      _ = (B - C) * R + C := by rw [h]

/-- Uniqueness on `ℓ^{OI}` (L630): for `B ≠ C` and `R ∈ ℓ^{OI}`, there exists a unique
`A ∈ ℓ^{OI}` with `planeRatio3 A B C = R`. -/
theorem planeRatio3_unique {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B C R : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C) :
    ∃! A : AffinePlane.LinePoint (lineOf L hOI), planeRatio3 hOI hB₁ A B C = R := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio3_unique hBC

/-- Standard Lean axioms witness for Remark 2 (L617) on the geometric line `ℓ^{OI}` of the
quaternion left-affine plane. -/
theorem leftAffine_quaternion_ratio3_ne_right :
    ∃ (B₁ : Quaternion ℝ × Quaternion ℝ)
      (hB₁ : B₁ ∉ lineOf (LeftAffineLine (Quaternion ℝ)) (xAxisO_ne_xAxisI (Quaternion ℝ))),
      let _ := (LeftAffineLine.isSkewFieldOps_xAxis (Quaternion ℝ) hB₁).toDivisionRing
        (AffinePlane.lineZero_ne_lineOne (xAxisO_ne_xAxisI (Quaternion ℝ)))
      ∃ A B C : AffinePlane.LinePoint
          (lineOf (LeftAffineLine (Quaternion ℝ)) (xAxisO_ne_xAxisI (Quaternion ℝ))),
        B ≠ C ∧ (B - C)⁻¹ * (A - C) ≠ (A - C) * (B - C)⁻¹ := by
  obtain ⟨B₁, hB₁, A, B, hB, hne⟩ := leftAffine_quaternion_ratio2_ne_right
  let hOI := xAxisO_ne_xAxisI (Quaternion ℝ)
  let _ := (LeftAffineLine.isSkewFieldOps_xAxis (Quaternion ℝ) hB₁).toDivisionRing
    (AffinePlane.lineZero_ne_lineOne hOI)
  refine ⟨B₁, hB₁, A, B, AffinePlane.lineZero _ hOI, hB, ?_⟩
  change (B - 0)⁻¹ * (A - 0) ≠ (A - 0) * (B - 0)⁻¹
  simpa only [sub_zero] using hne

/-- Theorem 10 (L632) on `ℓ^{OI}`: for `B ≠ C`,
`planeRatio3 (-A) (-B) (-C) = planeRatio3 A B C`. -/
theorem planeRatio3_neg {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI)) (hBC : B ≠ C) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio3 hOI hB₁ (-A) (-B) (-C) = planeRatio3 hOI hB₁ A B C := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio3_neg A B C hBC

/-- Theorem 11 (L653) on `ℓ^{OI}`:
`(planeRatio3 A B C)⁻¹ = planeRatio3 B A C` for `A ≠ C` and `B ≠ C`. -/
theorem planeRatio3_inv {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B C : AffinePlane.LinePoint (lineOf L hOI)} (hAC : A ≠ C) (hBC : B ≠ C) :
    let _ := desarguesDivisionRing hOI hB₁
    (planeRatio3 hOI hB₁ A B C)⁻¹ = planeRatio3 hOI hB₁ B A C := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio3_inv hAC hBC

/-- Properties 2 (L671–689) and Theorem 12 (L695) on `ℓ^{OI}`. -/
theorem planeRatio3_properties {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    (∀ A B C, A = B → C ≠ A → planeRatio3 hOI hB₁ A B C = AffinePlane.lineOne L hOI) ∧
      (∀ A B C, A = C → B ≠ C → planeRatio3 hOI hB₁ A B C = AffinePlane.lineZero L hOI) ∧
      (∀ A B C, B = C → A ≠ C →
        ¬ ∃ R, AffinePlane.lineMul hOI hB₁ (B - C) R = A - C) := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ⟨fun _ _ _ hAB hCA ↦ ratio3_eq_one_of_eq hAB hCA,
    fun _ _ _ hAC hBC ↦ ratio3_eq_zero_of_eq hAC hBC,
    fun _ _ _ hBC hAC ↦ ratio3_zero_denom_impossible hBC hAC⟩

/-- Theorem 13(1) (L719) and sharp repair of Theorem 13(2) (L719) on `ℓ^{OI}`. -/
theorem planeRatio3_luneburg_eq {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B C R : AffinePlane.LinePoint (lineOf L hOI)} :
    let _ := desarguesDivisionRing hOI hB₁
    (AffinePlane.lineMul hOI hB₁ (B - C) R = A - C → B = C → B = C ∧ C = A) ∧
      (AffinePlane.lineMul hOI hB₁ (B - C) R = A - C → A = C →
        R ≠ AffinePlane.lineZero L hOI → A = C ∧ C = B) := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ⟨fun hR hBC ↦ ratio3_luneburg_eq_right hR hBC,
    fun hR hAC hR0 ↦ ratio3_luneburg_eq_left hR hAC hR0⟩

/-- Translation invariance (Section 3 introduction) on `ℓ^{OI}`: for `B ≠ C`,
`r(A + T, B + T; C + T) = r(A, B; C)`. -/
theorem planeRatio3_add_right_invariant {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    (A B C T : AffinePlane.LinePoint (lineOf L hOI)) (hBC : B ≠ C) :
    planeRatio3 hOI hB₁ (AffinePlane.lineAdd hOI hB₁ A T)
        (AffinePlane.lineAdd hOI hB₁ B T) (AffinePlane.lineAdd hOI hB₁ C T) =
      planeRatio3 hOI hB₁ A B C := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio3_add_right_invariant A B C T hBC

/-- Left-dilation invariance (Section 3 introduction) on `ℓ^{OI}`: for `k ≠ O` and `B ≠ C`,
`r(k · A, k · B; k · C) = r(A, B; C)`. -/
theorem planeRatio3_left_mul_invariant {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {k : AffinePlane.LinePoint (lineOf L hOI)} (hk : k ≠ AffinePlane.lineZero L hOI)
    (A B C : AffinePlane.LinePoint (lineOf L hOI)) (hBC : B ≠ C) :
    planeRatio3 hOI hB₁ (AffinePlane.lineMul hOI hB₁ k A)
        (AffinePlane.lineMul hOI hB₁ k B) (AffinePlane.lineMul hOI hB₁ k C) =
      planeRatio3 hOI hB₁ A B C := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio3_left_mul_invariant hk A B C hBC

/-- Theorem 14 (L727) on `ℓ^{OI}`:
`r(A⁻¹, B⁻¹; C⁻¹) = B · r(A, B; C) · A⁻¹` for nonzero `A, B, C` with `A ≠ C`, `B ≠ C`. -/
theorem planeRatio3_inverses {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B C : AffinePlane.LinePoint (lineOf L hOI)}
    (hA : A ≠ AffinePlane.lineZero L hOI) (hB : B ≠ AffinePlane.lineZero L hOI)
    (hC : C ≠ AffinePlane.lineZero L hOI) (hAC : A ≠ C) (hBC : B ≠ C) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio3 hOI hB₁ A⁻¹ B⁻¹ C⁻¹ =
      AffinePlane.lineMul hOI hB₁ (AffinePlane.lineMul hOI hB₁ B (planeRatio3 hOI hB₁ A B C))
        A⁻¹ := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio3_inverses hA hB hC hAC hBC

/-- Corollary 1 (L766, Pappian case) on `ℓ^{OI}`: when `(P, L)` is additionally Pappian,
`r(A⁻¹, B⁻¹; C⁻¹) = r(A, B; C) · r(B, A; O)`. -/
theorem planeRatio3_inverses_pappian {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] [IsPappian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {A B C : AffinePlane.LinePoint (lineOf L hOI)}
    (hA : A ≠ AffinePlane.lineZero L hOI) (hB : B ≠ AffinePlane.lineZero L hOI)
    (hC : C ≠ AffinePlane.lineZero L hOI) (hAC : A ≠ C) (hBC : B ≠ C) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio3 hOI hB₁ A⁻¹ B⁻¹ C⁻¹ =
      AffinePlane.lineMul hOI hB₁ (planeRatio3 hOI hB₁ A B C)
        (planeRatio3 hOI hB₁ B A (AffinePlane.lineZero L hOI)) := by
  dsimp only
  let _ := desarguesDivisionRing hOI hB₁
  have hinv := planeRatio3_inverses hOI hB₁ hA hB hC hAC hBC
  dsimp only at hinv
  rw [hinv]
  have hcomm : ∀ x y : AffinePlane.LinePoint (lineOf L hOI), x * y = y * x := fun x y ↦ by
    rw [desarguesDivisionRing_mul hOI hB₁, pappus_lineMul_comm hOI hB₁,
      ← desarguesDivisionRing_mul hOI hB₁]
  change B * ratio3 A B C * A⁻¹ = ratio3 A B C * ratio3 B A 0
  rw [ratio3_def B A 0, sub_zero, sub_zero]
  calc B * ratio3 A B C * A⁻¹
      = ratio3 A B C * B * A⁻¹ := by rw [hcomm B (ratio3 A B C)]
    _ = ratio3 A B C * (B * A⁻¹) := mul_assoc _ _ _
    _ = ratio3 A B C * (A⁻¹ * B) := by rw [hcomm B A⁻¹]

/-- Line equation (L783–924) and midpoint/characteristic analysis (L810–884) on `ℓ^{OI}`. -/
theorem planeRatio3Map_linear_and_midpoint {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI) :
    let _ := desarguesDivisionRing hOI hB₁
    (∀ B C X, B ≠ C → planeRatio3Map hOI hB₁ B C X =
      AffinePlane.lineAdd hOI hB₁ (AffinePlane.lineMul hOI hB₁ (B - C)⁻¹ X)
        (-(AffinePlane.lineMul hOI hB₁ (B - C)⁻¹ C))) ∧
    (∀ B C M N, B ≠ C → (∀ X, planeRatio3Map hOI hB₁ B C X =
        AffinePlane.lineAdd hOI hB₁ (AffinePlane.lineMul hOI hB₁ M X) N) →
      M = (B - C)⁻¹ ∧ N = -(B - C)⁻¹ * C) ∧
    (∀ A B C M N, A ≠ B → C ≠ A → C ≠ B →
      planeRatio3Map hOI hB₁ C A B =
        AffinePlane.lineAdd hOI hB₁ (AffinePlane.lineMul hOI hB₁ M B) N →
      planeRatio3Map hOI hB₁ C B A =
        AffinePlane.lineAdd hOI hB₁ (AffinePlane.lineMul hOI hB₁ M A) N →
      M = (C - B)⁻¹ + (C - A)⁻¹ ∧
        (M = AffinePlane.lineZero L hOI ↔
          (2 : AffinePlane.LinePoint (lineOf L hOI)) ≠ AffinePlane.lineZero L hOI ∧
            AffinePlane.lineAdd hOI hB₁ C C = AffinePlane.lineAdd hOI hB₁ A B) ∧
        (M = AffinePlane.lineZero L hOI →
          N = AffinePlane.lineAdd hOI hB₁ (AffinePlane.lineOne L hOI)
            (AffinePlane.lineOne L hOI))) := by
  let _ := desarguesDivisionRing hOI hB₁
  have hmap : ∀ B C X, planeRatio3Map hOI hB₁ B C X = ratio3Map B C X :=
    fun B C X ↦ planeRatio3Map_eq_ratio3Map hOI hB₁ B C X
  simp only [hmap, ← desarguesDivisionRing_zero hOI hB₁, ← desarguesDivisionRing_one hOI hB₁,
    ← desarguesDivisionRing_add hOI hB₁, ← desarguesDivisionRing_mul hOI hB₁]
  refine ⟨fun _ _ X hBC ↦ by rw [ratio3Map_eq_linear hBC X, neg_mul],
    fun _ _ _ _ hBC h ↦ ratio3Map_coeffs_unique hBC h, fun A B C M N hAB hCA hCB hB hA ↦ ?_⟩
  rcases ratio3Map_eval_midpoint_char hAB hCA hCB hB hA with ⟨hM, hmid, hN⟩
  refine ⟨hM, hmid, fun hM0 ↦ ?_⟩
  calc N = 2 := hN hM0
    _ = 1 + 1 := one_add_one_eq_two.symm

/-- Theorem 15 (L937) on `ℓ^{OI}`: `r_{BC} : ℓ^{OI} → ℓ^{OI}` is bijective for `B ≠ C`. -/
theorem planeRatio3Map_bijective {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B C : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C) :
    Function.Bijective (planeRatio3Map hOI hB₁ B C) := by
  let _ := desarguesDivisionRing hOI hB₁
  have hfn : planeRatio3Map hOI hB₁ B C = ratio3Map B C :=
    funext fun X ↦ planeRatio3Map_eq_ratio3Map hOI hB₁ B C X
  rw [hfn]
  exact ratio3Map_bijective hBC

/-- Theorem 16 (L983) on `ℓ^{OI}`: for `B ≠ C`, `R₃` is an additive abelian subgroup under
`lineAdd`. -/
noncomputable def planeRatio3AddSubgroup {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B C : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C) :
    let _ := desarguesDivisionRing hOI hB₁
    AddSubgroup (AffinePlane.LinePoint (lineOf L hOI)) :=
  @ratio3AddSubgroup _ (desarguesDivisionRing hOI hB₁) B C hBC

/-- Membership in `planeRatio3AddSubgroup` agrees with `planeRatio3Set`. -/
lemma mem_planeRatio3AddSubgroup_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B C : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C)
    {r : AffinePlane.LinePoint (lineOf L hOI)} :
    let _ := desarguesDivisionRing hOI hB₁
    r ∈ planeRatio3AddSubgroup hOI hB₁ hBC ↔ r ∈ planeRatio3Set hOI hB₁ B C := by
  let _ := desarguesDivisionRing hOI hB₁
  rw [planeRatio3Set_eq_ratio3Set hOI hB₁ B C]
  exact mem_ratio3AddSubgroup_iff hBC

/-- Disproof of Theorem 17 (L1065) on `ℓ^{OI}`: for `B ≠ C`, `O ∈ R₃` lacks a
multiplicative inverse. -/
theorem planeRatio3Set_not_mulGroup {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B C : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C) :
    AffinePlane.lineZero L hOI ∈ planeRatio3Set hOI hB₁ B C ∧
      ¬ ∃ Y, AffinePlane.lineMul hOI hB₁ (AffinePlane.lineZero L hOI) Y =
        AffinePlane.lineOne L hOI := by
  let _ := desarguesDivisionRing hOI hB₁
  refine ⟨⟨C, ratio3_eq_zero_of_eq rfl hBC⟩, fun ⟨Y, hY⟩ ↦ ?_⟩
  rw [← desarguesDivisionRing_mul hOI hB₁, ← desarguesDivisionRing_zero hOI hB₁,
    ← desarguesDivisionRing_one hOI hB₁, zero_mul] at hY
  exact zero_ne_one hY

/-- Sharp repair of Theorem 17 (L1065) on `R₃ \ {O}` and Theorem 18 (L1112)
on `ℓ^{OI}`: nonzero elements of `R₃` have inverse `r_{XC}(B)` and satisfy
distributivity. -/
theorem planeRatio3Map_mul_swap_inv_and_distrib {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B C X : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C) (hXC : X ≠ C) :
    (planeRatio3Map hOI hB₁ B C X ∈ planeRatio3Set hOI hB₁ B C \ {AffinePlane.lineZero L hOI} ∧
      planeRatio3Map hOI hB₁ X C B ∈ planeRatio3Set hOI hB₁ B C \ {AffinePlane.lineZero L hOI} ∧
      AffinePlane.lineMul hOI hB₁ (planeRatio3Map hOI hB₁ B C X) (planeRatio3Map hOI hB₁ X C B) =
        AffinePlane.lineOne L hOI ∧
      AffinePlane.lineMul hOI hB₁ (planeRatio3Map hOI hB₁ X C B) (planeRatio3Map hOI hB₁ B C X) =
        AffinePlane.lineOne L hOI) ∧
    (∀ U V W : AffinePlane.LinePoint (lineOf L hOI),
      AffinePlane.lineMul hOI hB₁ (planeRatio3Map hOI hB₁ B C U)
          (AffinePlane.lineAdd hOI hB₁ (planeRatio3Map hOI hB₁ B C V)
            (planeRatio3Map hOI hB₁ B C W)) =
        AffinePlane.lineAdd hOI hB₁
          (AffinePlane.lineMul hOI hB₁ (planeRatio3Map hOI hB₁ B C U)
            (planeRatio3Map hOI hB₁ B C V))
          (AffinePlane.lineMul hOI hB₁ (planeRatio3Map hOI hB₁ B C U)
            (planeRatio3Map hOI hB₁ B C W)) ∧
      AffinePlane.lineMul hOI hB₁
          (AffinePlane.lineAdd hOI hB₁ (planeRatio3Map hOI hB₁ B C U)
            (planeRatio3Map hOI hB₁ B C V))
          (planeRatio3Map hOI hB₁ B C W) =
        AffinePlane.lineAdd hOI hB₁
          (AffinePlane.lineMul hOI hB₁ (planeRatio3Map hOI hB₁ B C U)
            (planeRatio3Map hOI hB₁ B C W))
          (AffinePlane.lineMul hOI hB₁ (planeRatio3Map hOI hB₁ B C V)
            (planeRatio3Map hOI hB₁ B C W))) := by
  let _ := desarguesDivisionRing hOI hB₁
  have hmap : ∀ P1 P2 Z, planeRatio3Map hOI hB₁ P1 P2 Z = ratio3Map P1 P2 Z :=
    fun P1 P2 Z ↦ planeRatio3Map_eq_ratio3Map hOI hB₁ P1 P2 Z
  simp only [planeRatio3Set_eq_ratio3Set hOI hB₁ B C, hmap,
    ← desarguesDivisionRing_zero hOI hB₁, ← desarguesDivisionRing_one hOI hB₁,
    ← desarguesDivisionRing_add hOI hB₁, ← desarguesDivisionRing_mul hOI hB₁]
  exact ⟨ratio3Map_mul_swap_inv hBC hXC,
    fun U V W ↦ ⟨ratio3Map_left_distrib hBC U V W, ratio3Map_right_distrib hBC U V W⟩⟩

/-- Theorem (L1150) on `ℓ^{OI}`: for `B ≠ C`, `R₃` is a sub-skew-field (`Subfield`) equal to
`⊤` of the Desargues line skew field `ℓ^{OI}` (and commutative when `[IsPappian P L]`). -/
noncomputable def planeRatio3Subfield {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B C : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C) :
    let _ := desarguesDivisionRing hOI hB₁
    Subfield (AffinePlane.LinePoint (lineOf L hOI)) :=
  @ratio3Subfield _ (desarguesDivisionRing hOI hB₁) B C hBC

/-- Equality `planeRatio3Subfield hOI hB₁ hBC = ⊤` on `ℓ^{OI}` (Theorem L1150). -/
theorem planeRatio3Subfield_eq_top {P L : Type*} [Membership P L] [AffinePlane P L]
    [IsDesarguesian P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ lineOf L hOI)
    {B C : AffinePlane.LinePoint (lineOf L hOI)} (hBC : B ≠ C) :
    let _ := desarguesDivisionRing hOI hB₁
    planeRatio3Subfield hOI hB₁ hBC = ⊤ := by
  let _ := desarguesDivisionRing hOI hB₁
  exact ratio3Subfield_eq_top hBC

end Section32OnDesarguesLine

section JointNonVacuity

/-- Joint non-vacuity witness for Sections 2–3: there exist genuine combinatorial Desarguesian
affine planes realizing every regime considered in the paper: (1) non-Pappian noncommutative
(`Quaternion ℝ`), (2) Pappian with characteristic `≠ 2` (`ℝ`), and (3) Pappian with
characteristic `2` (`ZMod 2`). -/
theorem desarguesPlaneRatios_nonvacuity :
    (IsDesarguesian (Quaternion ℝ × Quaternion ℝ) (LeftAffineLine (Quaternion ℝ)) ∧
      ¬ IsPappian (Quaternion ℝ × Quaternion ℝ) (LeftAffineLine (Quaternion ℝ))) ∧
    (IsDesarguesian (ℝ × ℝ) (AffinePlaneLine ℝ) ∧
      IsPappian (ℝ × ℝ) (AffinePlaneLine ℝ)) ∧
    (IsDesarguesian (ZMod 2 × ZMod 2) (AffinePlaneLine (ZMod 2)) ∧
      IsPappian (ZMod 2 × ZMod 2) (AffinePlaneLine (ZMod 2)) ∧
      IsDesarguesian (ZMod 2 × ZMod 2) (LeftAffineLine (ZMod 2)) ∧
      IsPappian (ZMod 2 × ZMod 2) (LeftAffineLine (ZMod 2)) ∧
      ∃ (B₁' : ZMod 2 × ZMod 2)
        (hB₁' : B₁' ∉ lineOf (LeftAffineLine (ZMod 2)) (xAxisO_ne_xAxisI (ZMod 2))),
        let _ := (LeftAffineLine.isSkewFieldOps_xAxis (ZMod 2) hB₁').toDivisionRing
            (AffinePlane.lineZero_ne_lineOne (xAxisO_ne_xAxisI (ZMod 2)))
        CharP (AffinePlane.LinePoint (lineOf (LeftAffineLine (ZMod 2))
          (xAxisO_ne_xAxisI (ZMod 2)))) 2) := by
  have hnot_pap : ¬ IsPappian (Quaternion ℝ × Quaternion ℝ) (LeftAffineLine (Quaternion ℝ)) := by
    intro _
    obtain ⟨B₁, hB₁, a, b, _, _, hne⟩ := leftAffine_quaternion_centralizer_noncomm
    exact hne (pappus_lineMul_comm (xAxisO_ne_xAxisI (Quaternion ℝ)) hB₁ a b)
  refine ⟨⟨inferInstance, hnot_pap⟩,
    ⟨isDesarguesian_coord ℝ, isPappian_coord ℝ⟩,
    ⟨isDesarguesian_coord (ZMod 2), isPappian_coord (ZMod 2), inferInstance, inferInstance, ?_⟩⟩
  have hB₁_left : ((0 : ZMod 2), (1 : ZMod 2)) ∉
      lineOf (LeftAffineLine (ZMod 2)) (xAxisO_ne_xAxisI (ZMod 2)) := by
    rw [mem_xAxis_iff]; simp
  refine ⟨(0, 1), hB₁_left, ?_⟩
  let _ := (LeftAffineLine.isSkewFieldOps_xAxis (ZMod 2) hB₁_left).toDivisionRing
    (AffinePlane.lineZero_ne_lineOne (xAxisO_ne_xAxisI (ZMod 2)))
  refine ⟨fun n ↦ ?_⟩
  have hn : (n : AffinePlane.LinePoint (lineOf (LeftAffineLine (ZMod 2))
      (xAxisO_ne_xAxisI (ZMod 2)))) = LeftAffineLine.xAxisEquiv (ZMod 2) (n : ZMod 2) := by
    induction n with
    | zero => exact LeftAffineLine.lineZero_xAxis (ZMod 2)
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih]
      change AffinePlane.lineAdd (xAxisO_ne_xAxisI (ZMod 2)) hB₁_left
          (LeftAffineLine.xAxisEquiv (ZMod 2) (k : ZMod 2))
          (AffinePlane.lineOne (LeftAffineLine (ZMod 2)) (xAxisO_ne_xAxisI (ZMod 2))) = _
      rw [LeftAffineLine.lineOne_xAxis (ZMod 2), LeftAffineLine.lineAdd_xAxis]
  rw [hn]
  constructor
  · intro h
    have hz : (n : ZMod 2) = 0 := by
      apply (LeftAffineLine.xAxisEquiv (ZMod 2)).injective
      exact h.trans (LeftAffineLine.lineZero_xAxis (ZMod 2))
    exact (ZMod.natCast_eq_zero_iff n 2).mp hz
  · intro hn2
    have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr hn2
    rw [hz]
    exact (LeftAffineLine.lineZero_xAxis (ZMod 2)).symm

end JointNonVacuity

end Papers.arxiv_2208_12745

end
