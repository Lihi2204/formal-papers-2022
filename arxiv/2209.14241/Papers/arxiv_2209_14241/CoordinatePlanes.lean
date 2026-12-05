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

public import PaperLib.Combinatorics.Configuration.LeftAffinePlane
public import Papers.arxiv_2209_14241.LineSkewField
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coordinate Desarguesian and Pappian Affine Planes

Uses the canonical left-affine coordinate planes `(D × D, Configuration.LeftAffineLine D)` over
division rings and `(K × K, Configuration.AffinePlaneLine K)` over fields from
`PaperLib.Combinatorics.Configuration.LeftAffinePlane`, establishes `RingEquiv` identifications
with their horizontal coordinate axes, transports geometric line arithmetic along incidence
isomorphisms, and exhibits the non-Pappian rational-quaternion plane and Euclidean Desarguesian
triangle witnesses under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2209.14241».divXAxisLine`,
  `Papers.«arxiv-2209.14241».mem_divXAxisLine_iff`,
  `Papers.«arxiv-2209.14241».divCoordLineRingEquiv`: horizontal coordinate axis `D × {0}` in
  `(D × D, Configuration.LeftAffineLine D)` and its `RingEquiv` identification with `D`.
- `Papers.«arxiv-2209.14241».xAxisLine`,
  `Papers.«arxiv-2209.14241».mem_xAxisLine_iff`,
  `Papers.«arxiv-2209.14241».coordLineRingEquiv`: horizontal coordinate axis `K × {0}` in
  `(K × K, Configuration.AffinePlaneLine K)` and its `RingEquiv` identification with `K`.
- `Papers.«arxiv-2209.14241».mapPt`,
  `Papers.«arxiv-2209.14241».iso_lineAdd_eq`,
  `Papers.«arxiv-2209.14241».iso_lineMul_eq`,
  `Papers.«arxiv-2209.14241».Iso.areDesarguesian`: transport of line points, synthetic
  geometric operations, and Desargues configurations along `Configuration.Iso`.
- `Papers.«arxiv-2209.14241».not_isPappian_quaternionRat`,
  `Papers.«arxiv-2209.14241».euclidPlaneDesarguesian`,
  `Papers.«arxiv-2209.14241».euclidPlanePappian`,
  `Papers.«arxiv-2209.14241».euclidPlane_example1_parallel`,
  `Papers.«arxiv-2209.14241».euclidPlane_example1_concurrent`: non-Pappian rational-quaternion
  witness and Euclidean coordinate plane Desarguesian triangle realizations.

## Source correspondence

Compiled source `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`
(`arXiv:2209.14241v1`), Sections 1.1–1.2:
- Example 1 (`lines 162–165`, `fig:DesarguesAxiom`): Euclidean plane Desarguesian triangles with
  parallel (`euclidPlane_example1_parallel`) and concurrent (`euclidPlane_example1_concurrent`)
  trace lines.
- Skew-field and field coordinatizations (`line 220`): division-ring coordinate planes
  (`divCoordLineRingEquiv`), field coordinate planes (`coordLineRingEquiv`), and non-Pappian
  witness (`not_isPappian_quaternionRat`).
-/

@[expose] public section

namespace Papers.arxiv_2209_14241

open _root_.Configuration PartialLinear AffinePlane
open scoped Quaternion

section CoordinatePlanes

/-- The horizontal coordinate axis `D × {0}` in `(D × D, Configuration.LeftAffineLine D)`. -/
noncomputable abbrev divXAxisLine (D : Type*) [DivisionRing D] :
    Configuration.LeftAffineLine D :=
  Configuration.lineOf (Configuration.LeftAffineLine D) (Configuration.xAxisO_ne_xAxisI D)

/-- Membership characterization for `divXAxisLine D`. -/
@[simp] lemma mem_divXAxisLine_iff {D : Type*} [DivisionRing D] {p : D × D} :
    p ∈ divXAxisLine D ↔ p.2 = 0 :=
  Configuration.mem_xAxis_iff p

private lemma lineMul_congr_origin {P L : Type*} [Membership P L] [AffinePlane P L]
    {l : L} {O₁ O₂ I₁ I₂ : LinePoint P l}
    (hOI₁ : O₁ ≠ I₁) (hOI₂ : O₂ ≠ I₂) (hO : O₁ = O₂) (hI : I₁ = I₂)
    (A B : LinePoint P l) : lineMul O₁ I₁ hOI₁ A B = lineMul O₂ I₂ hOI₂ A B := by
  subst hO hI; rfl

private lemma lineAdd_congr_origin {P L : Type*} [Membership P L] [AffinePlane P L]
    {l : L} {O₁ O₂ : LinePoint P l} (hO : O₁ = O₂)
    (A B : LinePoint P l) : lineAdd O₁ A B = lineAdd O₂ A B := by
  subst hO; rfl

private lemma xAxisEquiv_eq_self {D : Type*} [DivisionRing D]
    (A : LinePoint (D × D) (divXAxisLine D)) :
    LeftAffineLine.xAxisEquiv D A.1.1 = A :=
  Subtype.ext ((LeftAffineLine.xAxisEquiv_apply A.1.1).trans
    (Prod.ext rfl (mem_divXAxisLine_iff.mp A.2).symm))

/-- Canonical skew-field (`RingEquiv`) isomorphism between `LinePoint (D × D) (divXAxisLine D)`
(with origin `(0, 0)` and unit `(1, 0)`) and the division ring `D`. -/
noncomputable def divCoordLineRingEquiv (D : Type*) [DivisionRing D] :
    let _ : DivisionRing (LinePoint (D × D) (divXAxisLine D)) :=
      divisionRingOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
        ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
    LinePoint (D × D) (divXAxisLine D) ≃+* D := by
  let O : LinePoint (D × D) (divXAxisLine D) := ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
  let I : LinePoint (D × D) (divXAxisLine D) := ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩
  have hOI : O ≠ I := by simp [O, I]
  let _ : DivisionRing (LinePoint (D × D) (divXAxisLine D)) := divisionRingOfLine O I hOI
  have hB₁ : ((0 : D), (1 : D)) ∉ divXAxisLine D := by
    rw [mem_divXAxisLine_iff]
    exact one_ne_zero
  have hO : O = originOf (xAxisO_ne_xAxisI D) :=
    Subtype.ext (congrArg Subtype.val
      (AffinePlane.lineZero_def (L := LeftAffineLine D) (xAxisO_ne_xAxisI D))).symm
  have hI : I = unitOf (xAxisO_ne_xAxisI D) :=
    Subtype.ext (congrArg Subtype.val
      (AffinePlane.lineOne_def (L := LeftAffineLine D) (xAxisO_ne_xAxisI D))).symm
  exact
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, 0), mem_divXAxisLine_iff.mpr rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (mem_divXAxisLine_iff.mp p.2).symm)
      right_inv := fun _ => rfl
      map_mul' := fun A B => by
        change (lineMul O I hOI A B).1.1 = A.1.1 * B.1.1
        rw [lineMul_congr_origin hOI (AffinePlane.lineZero_ne_lineOne (xAxisO_ne_xAxisI D)) hO hI]
        conv_lhs => rw [← xAxisEquiv_eq_self A, ← xAxisEquiv_eq_self B]
        rw [lineMul_eq_configuration_lineMul (xAxisO_ne_xAxisI D) hB₁,
          LeftAffineLine.lineMul_xAxis hB₁, LeftAffineLine.xAxisEquiv_apply]
      map_add' := fun A B => by
        change (lineAdd O A B).1.1 = A.1.1 + B.1.1
        rw [lineAdd_congr_origin hO]
        conv_lhs => rw [← xAxisEquiv_eq_self A, ← xAxisEquiv_eq_self B]
        rw [lineAdd_eq_configuration_lineAdd (xAxisO_ne_xAxisI D) hB₁,
          LeftAffineLine.lineAdd_xAxis hB₁, LeftAffineLine.xAxisEquiv_apply] }

/-- The horizontal coordinate axis `K × {0}` in `(K × K, AffinePlaneLine K)`. -/
noncomputable def xAxisLine (K : Type*) [Field K] : AffinePlaneLine K :=
  (Configuration.leftAffineIsoCoord K).lineEquiv (divXAxisLine K)

/-- Membership characterization for `xAxisLine K`. -/
lemma mem_xAxisLine_iff {K : Type*} [Field K] {p : K × K} :
    p ∈ xAxisLine K ↔ p.2 = 0 := by
  have hm := (Configuration.leftAffineIsoCoord K).mem_iff (p := p) (l := divXAxisLine K)
  rw [Configuration.leftAffineIsoCoord_pointEquiv, Equiv.refl_apply] at hm
  exact Iff.trans (by rw [xAxisLine]; exact hm) (mem_divXAxisLine_iff (p := p))

section IsoLineTransport

variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
  [AffinePlane P₁ L₁] [AffinePlane P₂ L₂]

/-- Transport of a line point along an affine plane isomorphism. -/
def mapPt (e : Iso P₁ L₁ P₂ L₂) {l₁ : L₁} {l₂ : L₂} (hl : e.lineEquiv l₁ = l₂)
    (X : LinePoint P₁ l₁) : LinePoint P₂ l₂ :=
  ⟨e.pointEquiv X.1, hl ▸ e.mem_iff.mpr X.2⟩

private lemma iso_joinLine (e : Iso P₁ L₁ P₂ L₂) {A B : P₁} (hAB : A ≠ B) :
    e.lineEquiv (joinLine L₁ hAB) = joinLine L₂ (e.pointEquiv.injective.ne hAB) :=
  (eq_joinLine_of_mem L₂ (e.pointEquiv.injective.ne hAB) (e.mem_iff.mpr (left_mem_joinLine L₁ hAB))
    (e.mem_iff.mpr (right_mem_joinLine L₁ hAB)))

private lemma iso_parallelLine (e : Iso P₁ L₁ P₂ L₂) (l : L₁) (p : P₁) :
    e.lineEquiv (parallelLine P₁ l p) = parallelLine P₂ (e.lineEquiv l) (e.pointEquiv p) :=
  (eq_parallelLine_of_mem_parallel P₂ (e.mem_iff.mpr (mem_parallelLine P₁ l p))
    (e.parallel_iff.mpr (parallel_parallelLine P₁ l p)))

private lemma iso_interPoint (e : Iso P₁ L₁ P₂ L₂) {l m : L₁} {l' m' : L₂}
    (hl : e.lineEquiv l = l') (hm : e.lineEquiv m = m') (h : ¬ Parallel P₁ l m)
    (h' : ¬ Parallel P₂ l' m') :
    e.pointEquiv (AffinePlane.interPoint h) = AffinePlane.interPoint h' := by
  subst hl hm
  exact PartialLinear.eq_of_ne_line (fun he => h' (by rw [he]))
    (e.mem_iff.mpr (AffinePlane.interPoint_mem_left h)) (AffinePlane.interPoint_mem_left h')
    (e.mem_iff.mpr (AffinePlane.interPoint_mem_right h)) (AffinePlane.interPoint_mem_right h')

section

variable [IsDesarguesianAffinePlane P₁ L₁] [IsDesarguesianAffinePlane P₂ L₂]

/-- Transport of synthetic geometric addition `lineAdd` along an affine plane isomorphism. -/
lemma iso_lineAdd_eq (e : Iso P₁ L₁ P₂ L₂) {l₁ : L₁} {l₂ : L₂} (hl : e.lineEquiv l₁ = l₂)
    (O A B : LinePoint P₁ l₁) : e.pointEquiv (lineAdd O A B).1 =
      (lineAdd (mapPt e hl O) (mapPt e hl A) (mapPt e hl B)).1 := by
  subst hl
  obtain ⟨B₁, hB₁⟩ := exists_not_mem_line l₁
  have hB₁' : e.pointEquiv B₁ ∉ e.lineEquiv l₁ := mt e.mem_iff.mp hB₁
  rw [lineAdd_eq_lineAddWith O hB₁, lineAdd_eq_lineAddWith (mapPt e rfl O) hB₁']
  have hReq : e.pointEquiv (addAuxPoint O hB₁ A) =
      addAuxPoint (mapPt e rfl O) hB₁' (mapPt e rfl A) :=
    iso_interPoint e (iso_parallelLine e l₁ B₁)
      (by dsimp [mapPt]; rw [iso_parallelLine, iso_joinLine])
      (not_parallel_add_aux O hB₁ A) (not_parallel_add_aux (mapPt e rfl O) hB₁' (mapPt e rfl A))
  exact iso_interPoint e (by rw [iso_parallelLine, iso_joinLine, hReq]; rfl) rfl
    (not_parallel_add_step3 O hB₁ A B)
    (not_parallel_add_step3 (mapPt e rfl O) hB₁' (mapPt e rfl A) (mapPt e rfl B))

/-- Transport of synthetic geometric multiplication `lineMul` along an affine plane isomorphism. -/
lemma iso_lineMul_eq (e : Iso P₁ L₁ P₂ L₂) {l₁ : L₁} {l₂ : L₂} (hl : e.lineEquiv l₁ = l₂)
    (O I : LinePoint P₁ l₁) (hOI : O ≠ I) (A B : LinePoint P₁ l₁) :
    e.pointEquiv (lineMul O I hOI A B).1 = (lineMul (mapPt e hl O) (mapPt e hl I)
      (fun h => hOI (Subtype.ext (e.pointEquiv.injective (congrArg Subtype.val h))))
      (mapPt e hl A) (mapPt e hl B)).1 := by
  subst hl
  obtain ⟨B₁, hB₁⟩ := exists_not_mem_line l₁
  have hB₁' : e.pointEquiv B₁ ∉ e.lineEquiv l₁ := mt e.mem_iff.mp hB₁
  have hOI' : mapPt e rfl O ≠ mapPt e rfl I :=
    fun h => hOI (Subtype.ext (e.pointEquiv.injective (congrArg Subtype.val h)))
  rw [lineMul_eq_lineMulWith O I hOI hB₁,
    lineMul_eq_lineMulWith (mapPt e rfl O) (mapPt e rfl I) hOI' hB₁']
  have hPAeq : e.pointEquiv (mulAuxPoint O I hOI hB₁ A) =
      mulAuxPoint (mapPt e rfl O) (mapPt e rfl I) hOI' hB₁' (mapPt e rfl A) :=
    iso_interPoint e (by dsimp [mapPt]; rw [iso_parallelLine, iso_joinLine])
      (iso_joinLine e (ne_of_mem_not_mem O.2 hB₁)) (not_parallel_ray_side O I hOI hB₁ A)
      (not_parallel_ray_side (mapPt e rfl O) (mapPt e rfl I) hOI' hB₁' (mapPt e rfl A))
  exact iso_interPoint e (by rw [iso_parallelLine, iso_joinLine, hPAeq]; rfl) rfl
    (not_parallel_mul_step3 O I hOI hB₁ A B)
    (not_parallel_mul_step3 (mapPt e rfl O) (mapPt e rfl I) hOI' hB₁' (mapPt e rfl A)
      (mapPt e rfl B))

end

end IsoLineTransport

private lemma mapPt_lineAdd_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [AffinePlane P₁ L₁] [AffinePlane P₂ L₂] [IsDesarguesianAffinePlane P₁ L₁]
    [IsDesarguesianAffinePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) {l₁ : L₁} {l₂ : L₂}
    (hl : e.lineEquiv l₁ = l₂) {O₁ : LinePoint P₁ l₁} {O₂ : LinePoint P₂ l₂}
    {A₁ : LinePoint P₁ l₁} {A₂ : LinePoint P₂ l₂} {B₁ : LinePoint P₁ l₁} {B₂ : LinePoint P₂ l₂}
    (hO : mapPt e hl O₁ = O₂) (hA : mapPt e hl A₁ = A₂) (hB : mapPt e hl B₁ = B₂) :
    e.pointEquiv (lineAdd O₁ A₁ B₁).1 = (lineAdd O₂ A₂ B₂).1 := by
  subst hO hA hB; exact iso_lineAdd_eq e hl O₁ A₁ B₁

private lemma mapPt_lineMul_eq {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    [AffinePlane P₁ L₁] [AffinePlane P₂ L₂] [IsDesarguesianAffinePlane P₁ L₁]
    [IsDesarguesianAffinePlane P₂ L₂] (e : Iso P₁ L₁ P₂ L₂) {l₁ : L₁} {l₂ : L₂}
    (hl : e.lineEquiv l₁ = l₂) {O₁ : LinePoint P₁ l₁} {O₂ : LinePoint P₂ l₂}
    {I₁ : LinePoint P₁ l₁} {I₂ : LinePoint P₂ l₂} (hOI₁ : O₁ ≠ I₁) (hOI₂ : O₂ ≠ I₂)
    {A₁ : LinePoint P₁ l₁} {A₂ : LinePoint P₂ l₂} {B₁ : LinePoint P₁ l₁} {B₂ : LinePoint P₂ l₂}
    (hO : mapPt e hl O₁ = O₂) (hI : mapPt e hl I₁ = I₂)
    (hA : mapPt e hl A₁ = A₂) (hB : mapPt e hl B₁ = B₂) :
    e.pointEquiv (lineMul O₁ I₁ hOI₁ A₁ B₁).1 = (lineMul O₂ I₂ hOI₂ A₂ B₂).1 := by
  subst hO hI hA hB; rw [iso_lineMul_eq e hl, lineMul_congr_origin _ hOI₂ rfl rfl]

/-- Canonical field isomorphism between `LinePoint (K × K) (xAxisLine K)` (with origin `(0, 0)`
and unit `(1, 0)`) and the field `K`. -/
noncomputable def coordLineRingEquiv (K : Type*) [Field K] :
    let _ : DivisionRing (LinePoint (K × K) (xAxisLine K)) :=
      divisionRingOfLine
        (⟨((0 : K), (0 : K)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (K × K) (xAxisLine K))
        (⟨((1 : K), (0 : K)), mem_xAxisLine_iff.mpr rfl⟩ : LinePoint (K × K) (xAxisLine K))
        (ne_of_apply_ne (fun p => p.1.1) zero_ne_one)
    LinePoint (K × K) (xAxisLine K) ≃+* K := by
  let O : LinePoint (K × K) (xAxisLine K) := ⟨((0 : K), (0 : K)), mem_xAxisLine_iff.mpr rfl⟩
  let I : LinePoint (K × K) (xAxisLine K) := ⟨((1 : K), (0 : K)), mem_xAxisLine_iff.mpr rfl⟩
  have hOI : O ≠ I := ne_of_apply_ne (fun p => p.1.1) zero_ne_one
  let _ : DivisionRing (LinePoint (K × K) (xAxisLine K)) := divisionRingOfLine O I hOI
  let e := Configuration.leftAffineIsoCoord K
  have hl : e.lineEquiv (divXAxisLine K) = xAxisLine K := rfl
  let lift : LinePoint (K × K) (xAxisLine K) → LinePoint (K × K) (divXAxisLine K) :=
    fun A => ⟨A.1, mem_divXAxisLine_iff.mpr (mem_xAxisLine_iff.mp A.2)⟩
  have hlift : ∀ A, mapPt e hl (lift A) = A := fun A =>
    Subtype.ext (by simp [mapPt, e, Configuration.leftAffineIsoCoord_pointEquiv, lift])
  let O' := lift O; let I' := lift I
  have hOI' : O' ≠ I' := fun h => zero_ne_one (congrArg (fun p => p.1.1) h)
  have hB₁ : ((0 : K), (1 : K)) ∉ divXAxisLine K := by rw [mem_divXAxisLine_iff]; exact one_ne_zero
  have hO' : O' = originOf (xAxisO_ne_xAxisI K) :=
    Subtype.ext (congrArg Subtype.val
      (AffinePlane.lineZero_def (L := LeftAffineLine K) (xAxisO_ne_xAxisI K))).symm
  have hI' : I' = unitOf (xAxisO_ne_xAxisI K) :=
    Subtype.ext (congrArg Subtype.val
      (AffinePlane.lineOne_def (L := LeftAffineLine K) (xAxisO_ne_xAxisI K))).symm
  exact
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, (0 : K)), mem_xAxisLine_iff.mpr rfl⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (mem_xAxisLine_iff.mp p.2).symm)
      right_inv := fun _ => rfl
      map_mul' := fun A B => by
        have h1 := congrArg Prod.fst (mapPt_lineMul_eq e hl hOI' hOI (hlift O) (hlift I)
          (hlift A) (hlift B))
        change (lineMul O I hOI A B).1.1 = A.1.1 * B.1.1
        rw [← h1, lineMul_congr_origin hOI'
          (AffinePlane.lineZero_ne_lineOne (xAxisO_ne_xAxisI K)) hO' hI']
        conv_lhs => rw [← xAxisEquiv_eq_self (lift A), ← xAxisEquiv_eq_self (lift B)]
        rw [lineMul_eq_configuration_lineMul (xAxisO_ne_xAxisI K) hB₁,
          LeftAffineLine.lineMul_xAxis hB₁, LeftAffineLine.xAxisEquiv_apply]
        simp [e, Configuration.leftAffineIsoCoord_pointEquiv, lift]
      map_add' := fun A B => by
        have h1 := congrArg Prod.fst (mapPt_lineAdd_eq e hl (hlift O) (hlift A) (hlift B))
        change (lineAdd O A B).1.1 = A.1.1 + B.1.1
        rw [← h1, lineAdd_congr_origin hO']
        conv_lhs => rw [← xAxisEquiv_eq_self (lift A), ← xAxisEquiv_eq_self (lift B)]
        rw [lineAdd_eq_configuration_lineAdd (xAxisO_ne_xAxisI K) hB₁,
          LeftAffineLine.lineAdd_xAxis hB₁, LeftAffineLine.xAxisEquiv_apply]
        simp [e, Configuration.leftAffineIsoCoord_pointEquiv, lift] }

/-- The left-vector-space affine plane over `ℍ[ℚ]` is a Desarguesian affine plane
(`Configuration.isDesarguesian_leftAffine ℍ[ℚ]`) that is NOT Pappian. -/
theorem not_isPappian_quaternionRat :
    ¬ IsPappianAffinePlane (ℍ[ℚ] × ℍ[ℚ]) (Configuration.LeftAffineLine ℍ[ℚ]) := by
  intro hpap
  let _ : Field (LinePoint (ℍ[ℚ] × ℍ[ℚ]) (divXAxisLine ℍ[ℚ])) :=
    fieldOfLine ⟨(0, 0), mem_divXAxisLine_iff.mpr rfl⟩
      ⟨(1, 0), mem_divXAxisLine_iff.mpr rfl⟩ (by simp)
  let e := divCoordLineRingEquiv ℍ[ℚ]
  let qi : ℍ[ℚ] := ⟨0, 1, 0, 0⟩; let qj : ℍ[ℚ] := ⟨0, 0, 1, 0⟩
  have h := congrArg e (mul_comm (e.symm qi) (e.symm qj))
  simp only [RingEquiv.map_mul, RingEquiv.apply_symm_apply] at h
  rw [Quaternion.ext_iff] at h; norm_num [qi, qj] at h

/-- The Euclidean coordinate plane `ℝ × ℝ` is Desarguesian. -/
theorem euclidPlaneDesarguesian : IsDesarguesianAffinePlane (ℝ × ℝ) (AffinePlaneLine ℝ) :=
  inferInstance

/-- The Euclidean coordinate plane `ℝ × ℝ` is Pappian. -/
theorem euclidPlanePappian : IsPappianAffinePlane (ℝ × ℝ) (AffinePlaneLine ℝ) :=
  inferInstance

/-- Transport a Desarguesian triangle configuration forward along an incidence isomorphism
`Configuration.Iso`. -/
theorem Iso.areDesarguesian {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) {A B C A' B' C' : P₁} {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L₁}
    (hd : AreDesarguesian A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C') :
    AreDesarguesian (e.pointEquiv A) (e.pointEquiv B) (e.pointEquiv C)
      (e.pointEquiv A') (e.pointEquiv B') (e.pointEquiv C')
      (e.lineEquiv lAA') (e.lineEquiv lBB') (e.lineEquiv lCC')
      (e.lineEquiv lAB) (e.lineEquiv lA'B') (e.lineEquiv lBC) (e.lineEquiv lB'C')
      (e.lineEquiv lAC) (e.lineEquiv lA'C') := by
  have hm {p l} := e.mem_iff (p := p) (l := l)
  have hp {l₁ l₂} := e.parallel_iff (l₁ := l₁) (l₂ := l₂)
  have hi := e.pointEquiv.injective; have hli := e.lineEquiv.injective
  change _root_.Configuration.IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C'
    lAC lA'C' at hd
  change _root_.Configuration.IsDesarguesConfig (e.pointEquiv A) (e.pointEquiv B) (e.pointEquiv C)
    (e.pointEquiv A') (e.pointEquiv B') (e.pointEquiv C') (e.lineEquiv lAA') (e.lineEquiv lBB')
    (e.lineEquiv lCC') (e.lineEquiv lAB) (e.lineEquiv lA'B') (e.lineEquiv lBC)
    (e.lineEquiv lB'C') (e.lineEquiv lAC) (e.lineEquiv lA'C')
  rw [_root_.Configuration.isDesarguesConfig_def] at hd ⊢
  refine ⟨⟨hm.mpr hd.1.1, hm.mpr hd.1.2⟩, ⟨hm.mpr hd.2.1.1, hm.mpr hd.2.1.2⟩,
    ⟨hm.mpr hd.2.2.1.1, hm.mpr hd.2.2.1.2⟩, ⟨hm.mpr hd.2.2.2.1.1, hm.mpr hd.2.2.2.1.2⟩,
    ⟨hm.mpr hd.2.2.2.2.1.1, hm.mpr hd.2.2.2.2.1.2⟩,
    ⟨hm.mpr hd.2.2.2.2.2.1.1, hm.mpr hd.2.2.2.2.2.1.2⟩,
    ⟨hm.mpr hd.2.2.2.2.2.2.1.1, hm.mpr hd.2.2.2.2.2.2.1.2⟩,
    ⟨hm.mpr hd.2.2.2.2.2.2.2.1.1, hm.mpr hd.2.2.2.2.2.2.2.1.2⟩,
    ⟨hm.mpr hd.2.2.2.2.2.2.2.2.1.1, hm.mpr hd.2.2.2.2.2.2.2.2.1.2⟩,
    hi.ne hd.2.2.2.2.2.2.2.2.2.1, hi.ne hd.2.2.2.2.2.2.2.2.2.2.1,
    hli.ne hd.2.2.2.2.2.2.2.2.2.2.2.1, hli.ne hd.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, hp.mpr hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.mpr hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hd.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.elim
      (fun ⟨h₁, h₂⟩ => Or.inl ⟨hp.mpr h₁, hp.mpr h₂⟩)
      (fun ⟨O₀, h₁, h₂, h₃⟩ => Or.inr ⟨e.pointEquiv O₀, hm.mpr h₁, hm.mpr h₂, hm.mpr h₃⟩)⟩
  change ([lAA', lBB', lCC', lAC, lA'C'].map e.lineEquiv).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1.imp fun hne hab => hne (hli hab)

private lemma leftAffine_parallel_of_smul {K : Type*} [Field K]
    {p₁ p₂ v₁ v₂ : K × K} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (c : K) (hc : c ≠ 0)
    (hvc : v₂ = (c * v₁.1, c * v₁.2)) :
    Parallel (K × K) (LeftAffineLine.mkDir p₁ v₁ hv₁) (LeftAffineLine.mkDir p₂ v₂ hv₂) := by
  have hsub : LeftAffineLine.mkDir p₂ v₂ hv₂ = LeftAffineLine.mkDir p₂ v₁ hv₁ := by
    ext p; change p ∈ LeftAffineLine.mkDir p₂ v₂ hv₂ ↔ p ∈ LeftAffineLine.mkDir p₂ v₁ hv₁
    simp only [LeftAffineLine.mem_mkDir, hvc]
    refine ⟨fun ⟨t, ht⟩ => ⟨t * c, ?_⟩, fun ⟨t, ht⟩ => ⟨t * c⁻¹, ?_⟩⟩
    · rw [ht]; ext <;> dsimp <;> ring
    · rw [ht]; ext <;> dsimp <;> field_simp
  rw [hsub]
  by_cases hp₂ : p₂ ∈ LeftAffineLine.mkDir p₁ v₁ hv₁
  · obtain ⟨t₀, ht₀⟩ := (LeftAffineLine.mem_mkDir hv₁).mp hp₂
    left; ext p; change p ∈ LeftAffineLine.mkDir p₁ v₁ hv₁ ↔ p ∈ LeftAffineLine.mkDir p₂ v₁ hv₁
    simp only [LeftAffineLine.mem_mkDir]
    refine ⟨fun ⟨t, ht⟩ => ⟨t - t₀, ?_⟩, fun ⟨t, ht⟩ => ⟨t₀ + t, ?_⟩⟩
    · rw [ht, ht₀]; ext <;> dsimp <;> ring
    · rw [ht, ht₀]; ext <;> dsimp <;> ring
  · right; intro q ⟨hq₁, hq₂⟩
    obtain ⟨t₁, rfl⟩ := (LeftAffineLine.mem_mkDir hv₁).mp hq₁
    obtain ⟨t₂, hq₂⟩ := (LeftAffineLine.mem_mkDir hv₁).mp hq₂
    apply hp₂; refine (LeftAffineLine.mem_mkDir hv₁).mpr ⟨t₁ - t₂, Prod.ext ?_ ?_⟩
    · have hx := (congrArg Prod.fst hq₂).symm; dsimp at hx ⊢
      calc p₂.1 = p₂.1 + t₂ * v₁.1 - t₂ * v₁.1 := by ring
        _ = p₁.1 + t₁ * v₁.1 - t₂ * v₁.1 := by rw [hx]
        _ = p₁.1 + (t₁ - t₂) * v₁.1 := by ring
    · have hy := (congrArg Prod.snd hq₂).symm; dsimp at hy ⊢
      calc p₂.2 = p₂.2 + t₂ * v₁.2 - t₂ * v₁.2 := by ring
        _ = p₁.2 + t₁ * v₁.2 - t₂ * v₁.2 := by rw [hy]
        _ = p₁.2 + (t₁ - t₂) * v₁.2 := by ring

private lemma mkDir_mem_zero {p₀ v₀ : ℝ × ℝ} (hv : v₀ ≠ 0) :
    p₀ ∈ LeftAffineLine.mkDir p₀ v₀ hv :=
  (LeftAffineLine.mem_mkDir hv).mpr ⟨0, by simp⟩

private lemma mkDir_mem_01 {p₀ v₀ q : ℝ × ℝ} (hv : v₀ ≠ 0)
    (h1 : q.1 = p₀.1 + v₀.1 := by norm_num) (h2 : q.2 = p₀.2 + v₀.2 := by norm_num) :
    p₀ ∈ LeftAffineLine.mkDir p₀ v₀ hv ∧ q ∈ LeftAffineLine.mkDir p₀ v₀ hv :=
  ⟨mkDir_mem_zero hv, (LeftAffineLine.mem_mkDir hv).mpr ⟨1, Prod.ext (by simp [h1]) (by simp [h2])⟩⟩

private lemma mkDir_mem_two {p₀ v₀ q : ℝ × ℝ} (hv : v₀ ≠ 0)
    (h1 : q.1 = p₀.1 + 2 * v₀.1 := by norm_num) (h2 : q.2 = p₀.2 + 2 * v₀.2 := by norm_num) :
    q ∈ LeftAffineLine.mkDir p₀ v₀ hv :=
  (LeftAffineLine.mem_mkDir hv).mpr ⟨2, Prod.ext (by simp [h1]) (by simp [h2])⟩

private lemma mkDir_mem_12 {p₀ v₀ q₁ q₂ : ℝ × ℝ} (hv : v₀ ≠ 0)
    (h1 : q₁.1 = p₀.1 + v₀.1 := by norm_num) (h2 : q₁.2 = p₀.2 + v₀.2 := by norm_num)
    (h3 : q₂.1 = p₀.1 + 2 * v₀.1 := by norm_num) (h4 : q₂.2 = p₀.2 + 2 * v₀.2 := by norm_num) :
    q₁ ∈ LeftAffineLine.mkDir p₀ v₀ hv ∧ q₂ ∈ LeftAffineLine.mkDir p₀ v₀ hv :=
  ⟨(mkDir_mem_01 hv h1 h2).2, mkDir_mem_two hv h3 h4⟩

private lemma mkDir_ne_of_pt {p₀ v₀ q₀ w₀ q : ℝ × ℝ} {hv : v₀ ≠ 0} {hw : w₀ ≠ 0}
    (hq : q ∈ LeftAffineLine.mkDir p₀ v₀ hv) (a b : ℝ)
    (hab : ∀ t : ℝ, a * (q₀.1 + t * w₀.1) + b * (q₀.2 + t * w₀.2) ≠ a * q.1 + b * q.2 :=
      by intro t; ring_nf; norm_num) :
    LeftAffineLine.mkDir p₀ v₀ hv ≠ LeftAffineLine.mkDir q₀ w₀ hw := by
  intro e; obtain ⟨t, ht⟩ := (LeftAffineLine.mem_mkDir hw).mp (e ▸ hq)
  have h1 := congrArg Prod.fst ht; have h2 := congrArg Prod.snd ht; dsimp at h1 h2
  exact hab t (by rw [← h1, ← h2])

/-- Concrete Desarguesian translated triangles `(0, 2), (0, 0), (1, 1)` and `(3, 2), (3, 0), (4, 1)`
in the Euclidean coordinate plane `ℝ × ℝ` with parallel trace lines and parallel third sides. -/
theorem euclidPlane_example1_parallel :
    ∃ lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : AffinePlaneLine ℝ,
      AreDesarguesian ((0 : ℝ), 2) (0, 0) (1, 1) (3, 2) (3, 0) (4, 1)
        lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' ∧
      Parallel (ℝ × ℝ) lAA' lBB' ∧ Parallel (ℝ × ℝ) lBB' lCC' ∧ Parallel (ℝ × ℝ) lAC lA'C' := by
  let lAA' := LeftAffineLine.mkDir ((0 : ℝ), 2) (3, 0) (by simp)
  let lBB' := LeftAffineLine.mkDir ((0 : ℝ), 0) (3, 0) (by simp)
  let lCC' := LeftAffineLine.mkDir ((1 : ℝ), 1) (3, 0) (by simp)
  let lAB := LeftAffineLine.mkDir ((0 : ℝ), 2) (0, -2) (by simp)
  let lA'B' := LeftAffineLine.mkDir ((3 : ℝ), 2) (0, -2) (by simp)
  let lBC := LeftAffineLine.mkDir ((0 : ℝ), 0) (1, 1) (by simp)
  let lB'C' := LeftAffineLine.mkDir ((3 : ℝ), 0) (1, 1) (by simp)
  let lAC := LeftAffineLine.mkDir ((0 : ℝ), 2) (1, -1) (by simp)
  let lA'C' := LeftAffineLine.mkDir ((3 : ℝ), 2) (1, -1) (by simp)
  have hd : AreDesarguesian ((0 : ℝ), 2) (0, 0) (1, 1) (3, 2) (3, 0) (4, 1)
      lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' := by
    change _root_.Configuration.IsDesarguesConfig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [_root_.Configuration.isDesarguesConfig_def]
    refine ⟨mkDir_mem_01 _, mkDir_mem_01 _, mkDir_mem_01 _, mkDir_mem_01 _, mkDir_mem_01 _,
      mkDir_mem_01 _, mkDir_mem_01 _, mkDir_mem_01 _, mkDir_mem_01 _, by simp, by simp,
      mkDir_ne_of_pt (mkDir_mem_zero _) 1 0, mkDir_ne_of_pt (mkDir_mem_zero _) 1 (-1), ?_,
      leftAffine_parallel_of_smul _ _ 1 one_ne_zero (by ext <;> norm_num),
      leftAffine_parallel_of_smul _ _ 1 one_ne_zero (by ext <;> norm_num),
      Or.inl ⟨leftAffine_parallel_of_smul _ _ 1 one_ne_zero (by ext <;> norm_num),
        leftAffine_parallel_of_smul _ _ 1 one_ne_zero (by ext <;> norm_num)⟩⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨mkDir_ne_of_pt (mkDir_mem_zero _) 0 1, mkDir_ne_of_pt (mkDir_mem_zero _) 0 1,
        mkDir_ne_of_pt (q := ((3 : ℝ), 2)) (mkDir_mem_01 _).2 1 1,
        mkDir_ne_of_pt (mkDir_mem_zero _) 1 1⟩,
      ⟨mkDir_ne_of_pt (mkDir_mem_zero _) 0 1, mkDir_ne_of_pt (mkDir_mem_zero _) 1 1,
        mkDir_ne_of_pt (mkDir_mem_zero _) 1 1⟩,
      ⟨mkDir_ne_of_pt (q := ((4 : ℝ), 1)) (mkDir_mem_01 _).2 1 1,
        mkDir_ne_of_pt (mkDir_mem_zero _) 1 1⟩,
      ⟨mkDir_ne_of_pt (mkDir_mem_zero _) 1 1, fun _ h => nomatch h⟩⟩
  let e := Configuration.leftAffineIsoCoord ℝ
  have hd' := Iso.areDesarguesian e hd
  rw [Configuration.leftAffineIsoCoord_pointEquiv] at hd'
  refine ⟨_, _, _, _, _, _, _, _, _, hd', ?_, ?_, IsDesarguesianAffinePlane.desargues hd'⟩
  · exact e.parallel_iff.mpr (leftAffine_parallel_of_smul _ _ 1 one_ne_zero (by ext <;> norm_num))
  · exact e.parallel_iff.mpr (leftAffine_parallel_of_smul _ _ 1 one_ne_zero (by ext <;> norm_num))

/-- Concrete Desarguesian homothetic triangles `(1, 0), (0, 1), (1, 1)` and `(2, 0), (0, 2), (2, 2)`
from center `(0, 0)` in the Euclidean coordinate plane `ℝ × ℝ` with parallel third sides. -/
theorem euclidPlane_example1_concurrent :
    ∃ lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : AffinePlaneLine ℝ,
      AreDesarguesian ((1 : ℝ), 0) (0, 1) (1, 1) (2, 0) (0, 2) (2, 2)
        lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' ∧
      ((0 : ℝ), 0) ∈ lAA' ∧ ((0 : ℝ), 0) ∈ lBB' ∧ ((0 : ℝ), 0) ∈ lCC' ∧
      Parallel (ℝ × ℝ) lAC lA'C' := by
  let lAA' := LeftAffineLine.mkDir ((0 : ℝ), 0) (1, 0) (by simp)
  let lBB' := LeftAffineLine.mkDir ((0 : ℝ), 0) (0, 1) (by simp)
  let lCC' := LeftAffineLine.mkDir ((0 : ℝ), 0) (1, 1) (by simp)
  let lAB := LeftAffineLine.mkDir ((1 : ℝ), 0) (-1, 1) (by simp)
  let lA'B' := LeftAffineLine.mkDir ((2 : ℝ), 0) (-2, 2) (by simp)
  let lBC := LeftAffineLine.mkDir ((0 : ℝ), 1) (1, 0) (by simp)
  let lB'C' := LeftAffineLine.mkDir ((0 : ℝ), 2) (2, 0) (by simp)
  let lAC := LeftAffineLine.mkDir ((1 : ℝ), 0) (0, 1) (by simp)
  let lA'C' := LeftAffineLine.mkDir ((2 : ℝ), 0) (0, 2) (by simp)
  have hd : AreDesarguesian ((1 : ℝ), 0) (0, 1) (1, 1) (2, 0) (0, 2) (2, 2)
      lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' := by
    change _root_.Configuration.IsDesarguesConfig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [_root_.Configuration.isDesarguesConfig_def]
    refine ⟨mkDir_mem_12 _, mkDir_mem_12 _, mkDir_mem_12 _, mkDir_mem_01 _, mkDir_mem_01 _,
      mkDir_mem_01 _, mkDir_mem_01 _, mkDir_mem_01 _, mkDir_mem_01 _, by simp, by simp,
      mkDir_ne_of_pt (q := ((1 : ℝ), 0)) (mkDir_mem_zero _) 1 1,
      mkDir_ne_of_pt (q := ((0 : ℝ), 1)) (mkDir_mem_zero _) 0 1, ?_,
      leftAffine_parallel_of_smul _ _ 2 (by norm_num) (by ext <;> norm_num),
      leftAffine_parallel_of_smul _ _ 2 (by norm_num) (by ext <;> norm_num),
      Or.inr ⟨(0, 0), mkDir_mem_zero _, mkDir_mem_zero _, mkDir_mem_zero _⟩⟩
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true]
    refine ⟨⟨mkDir_ne_of_pt (q := ((1 : ℝ), 0)) (mkDir_mem_01 _).2 1 0,
        mkDir_ne_of_pt (q := ((1 : ℝ), 0)) (mkDir_mem_01 _).2 1 (-1),
        mkDir_ne_of_pt (mkDir_mem_two (q := ((2 : ℝ), 0)) _) 1 0,
        mkDir_ne_of_pt (q := ((1 : ℝ), 0)) (mkDir_mem_01 _).2 1 0⟩,
      ⟨mkDir_ne_of_pt (q := ((0 : ℝ), 1)) (mkDir_mem_01 _).2 1 (-1),
        mkDir_ne_of_pt (q := ((0 : ℝ), 1)) (mkDir_mem_01 _).2 1 0,
        mkDir_ne_of_pt (q := ((0 : ℝ), 1)) (mkDir_mem_01 _).2 1 0⟩,
      ⟨mkDir_ne_of_pt (q := ((0 : ℝ), 0)) (mkDir_mem_zero _) 1 0,
        mkDir_ne_of_pt (q := ((1 : ℝ), 1)) (mkDir_mem_01 _).2 1 0⟩,
      ⟨mkDir_ne_of_pt (mkDir_mem_zero _) 1 0, fun _ h => nomatch h⟩⟩
  let e := Configuration.leftAffineIsoCoord ℝ
  have hd' := Iso.areDesarguesian e hd
  rw [Configuration.leftAffineIsoCoord_pointEquiv] at hd'
  refine ⟨_, _, _, _, _, _, _, _, _, hd', ?_, ?_, ?_, IsDesarguesianAffinePlane.desargues hd'⟩
  · simpa [e, Configuration.leftAffineIsoCoord_pointEquiv] using e.mem_iff.mpr (mkDir_mem_zero _)
  · simpa [e, Configuration.leftAffineIsoCoord_pointEquiv] using e.mem_iff.mpr (mkDir_mem_zero _)
  · simpa [e, Configuration.leftAffineIsoCoord_pointEquiv] using e.mem_iff.mpr (mkDir_mem_zero _)

end CoordinatePlanes

end Papers.arxiv_2209_14241
