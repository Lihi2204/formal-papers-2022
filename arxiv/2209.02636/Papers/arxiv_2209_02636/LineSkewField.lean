module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Progress in
   Invariant and Preserving Transforms for the Ratio of Co-Linear Points in the Desargues Affine
   Plane Skew Field", arXiv:2209.02636 (v1), https://arxiv.org/abs/2209.02636, DOI:
   https://doi.org/10.5269/bspm.68800. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Defs
public import Papers.arxiv_2209_02636.DesarguesTransforms

import Mathlib.Algebra.Field.Basic

/-!
# Coordinatization Skew Field on a Line of a Desargues Affine Plane

Geometric addition and multiplication algorithms on a line `ℓ^{OI}` of a Desargues affine plane,
independence of the auxiliary point `B₁ ∉ ℓ^{OI}`, and the induced `DivisionRing` structure on
`LinePoint L hOI`.

## Main declarations

- `Papers.«arxiv-2209.02636».LinePoint`, `Papers.«arxiv-2209.02636».zeroPoint`,
  `Papers.«arxiv-2209.02636».unitPoint`:
  points on the line `joinLine L hOI` with origin `O` and unit `I`.
- `Papers.«arxiv-2209.02636».lineAddAux`, `Papers.«arxiv-2209.02636».lineMulAux`:
  geometric addition and multiplication algorithms with respect to an auxiliary point `B₁ ∉ ℓ^{OI}`.
- `Papers.«arxiv-2209.02636».lineAddAux_indep`, `Papers.«arxiv-2209.02636».lineMulAux_indep`,
  `Papers.«arxiv-2209.02636».instDivisionRingLinePoint`:
  independence of `B₁` and the skew-field (`DivisionRing`) structure on `LinePoint L hOI`.

## Source correspondence

- `ZakaPeters-ratio-transforms-R13-04Sept.2022.tex` (`arXiv:2209.02636v1`), Section 1:
  - Addition Algorithm (lines 174–179, Fig. 2(a)): `lineAddAux`, `lineAddAux_eq_translation`.
  - Multiplication Algorithm (lines 181–186, Fig. 2(b)): `lineMulAux`,
    `lineMulAux_eq_centralDilatation`.
  - Skew-field structure on `(ℓ^{OI}, +, ·)` (line 197): `instDivisionRingLinePoint`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02636

open Configuration

section LineCarrier

/-- Points incident with the line `joinLine L hOI` spanned by distinct points `O ≠ I`. -/
abbrev LinePoint {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]
    {O I : P} (hOI : O ≠ I) : Type _ :=
  {p : P // p ∈ joinLine L hOI}

/-- The origin `O` as an element of `LinePoint L hOI`. -/
def zeroPoint {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]
    {O I : P} (hOI : O ≠ I) : LinePoint L hOI :=
  ⟨O, left_mem_joinLine hOI⟩

/-- The unit `I` as an element of `LinePoint L hOI`. -/
def unitPoint {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]
    {O I : P} (hOI : O ≠ I) : LinePoint L hOI :=
  ⟨I, right_mem_joinLine hOI⟩

@[simp] lemma zeroPoint_val {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]
    {O I : P} (hOI : O ≠ I) : (zeroPoint L hOI).1 = O := rfl

@[simp] lemma unitPoint_val {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]
    {O I : P} (hOI : O ≠ I) : (unitPoint L hOI).1 = I := rfl

/-- `zeroPoint` and `unitPoint` are distinct since `O ≠ I`. -/
lemma zeroPoint_ne_unitPoint {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]
    {O I : P} (hOI : O ≠ I) : zeroPoint L hOI ≠ unitPoint L hOI :=
  fun h ↦ hOI (congrArg Subtype.val h)

end LineCarrier

end Papers.arxiv_2209_02636

end

public section

namespace Papers.arxiv_2209_02636

open Configuration

section GeometricAlgorithms

private lemma line_ne_of_not_mem {P L : Type*} [Membership P L]
    {X B₁ : P} {l : L} (hX : X ∈ l) (hB₁ : B₁ ∉ l) : X ≠ B₁ :=
  fun e ↦ hB₁ (e ▸ hX)

private lemma not_parallel_offLine_line {P : Type*} (L : Type*) [Membership P L]
    [AffinePlane P L] {X B₁ : P} {l : L} (hX : X ∈ l) (hB₁ : B₁ ∉ l) :
    ¬ Parallel P (joinLine L (line_ne_of_not_mem hX hB₁)) l :=
  fun hpar ↦ hB₁ (hpar.eq_of_mem (left_mem_joinLine _) hX ▸ right_mem_joinLine _)

private lemma not_parallel_two_rays {P : Type*} (L : Type*) [Membership P L]
    [AffinePlane P L] {O I B₁ : P} (hOI : O ≠ I) (hB₁ : B₁ ∉ joinLine L hOI) :
    ¬ Parallel P (joinLine L (line_ne_of_not_mem (right_mem_joinLine (L := L) hOI) hB₁))
      (joinLine L (line_ne_of_not_mem (left_mem_joinLine (L := L) hOI) hB₁)) := by
  intro hpar
  have hIB₁ := line_ne_of_not_mem (right_mem_joinLine (L := L) hOI) hB₁
  have hOB₁ := line_ne_of_not_mem (left_mem_joinLine (L := L) hOI) hB₁
  have heq : joinLine L hIB₁ = joinLine L hOB₁ :=
    hpar.eq_of_mem (right_mem_joinLine hIB₁) (right_mem_joinLine hOB₁)
  have hmem : joinLine L hOI = joinLine L hOB₁ :=
    eq_joinLine_of_mem hOI (left_mem_joinLine hOB₁) (heq ▸ left_mem_joinLine hIB₁)
  exact hB₁ (hmem ▸ right_mem_joinLine hOB₁)

variable {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]

/-- **Addition Algorithm** (Section 1, lines 174–179, Fig. 2(a)):
given `O ≠ I`, an auxiliary point `B₁ ∉ joinLine L hOI`, and `A, B ∈ joinLine L hOI`:
- `P₁ = parallelLineThrough B₁ (joinLine L hOI) ∩ parallelLineThrough A (joinLine L hOB₁)`
- `C = parallelLineThrough P₁ (joinLine L hBB₁) ∩ joinLine L hOI`. -/
noncomputable def lineAddAux {O I : P} (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ joinLine L hOI)
    (A B : LinePoint L hOI) : LinePoint L hOI :=
  let lOI := joinLine L hOI
  let hOB₁ : O ≠ B₁ := line_ne_of_not_mem (left_mem_joinLine hOI) hB₁
  let hBB₁ : B.1 ≠ B₁ := line_ne_of_not_mem B.2 hB₁
  let hnp₁ : ¬ Parallel P (parallelLineThrough B₁ lOI)
      (parallelLineThrough A.1 (joinLine L hOB₁)) :=
    not_parallel_parallelLineThrough
      (fun hpar ↦ not_parallel_offLine_line L (left_mem_joinLine hOI) hB₁ hpar.symm)
      B₁ A.1
  let P₁ := interLine hnp₁
  let hnp₂ : ¬ Parallel P (parallelLineThrough P₁ (joinLine L hBB₁)) lOI :=
    fun hpar ↦ not_parallel_offLine_line L B.2 hB₁
      ((parallel_parallelLineThrough P₁ (joinLine L hBB₁)).symm.trans hpar)
  ⟨interLine hnp₂, interLine_mem_right hnp₂⟩

/-- **Multiplication Algorithm** (Section 1, lines 181–186, Fig. 2(b)):
given `O ≠ I`, an auxiliary point `B₁ ∉ joinLine L hOI`, and `A, B ∈ joinLine L hOI`:
- `P₁ = parallelLineThrough A (joinLine L hIB₁) ∩ joinLine L hOB₁`
- `C = parallelLineThrough P₁ (joinLine L hBB₁) ∩ joinLine L hOI`. -/
noncomputable def lineMulAux {O I : P} (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ joinLine L hOI)
    (A B : LinePoint L hOI) : LinePoint L hOI :=
  let lOI := joinLine L hOI
  let hOB₁ : O ≠ B₁ := line_ne_of_not_mem (left_mem_joinLine hOI) hB₁
  let hIB₁ : I ≠ B₁ := line_ne_of_not_mem (right_mem_joinLine hOI) hB₁
  let hBB₁ : B.1 ≠ B₁ := line_ne_of_not_mem B.2 hB₁
  let hnp₁ : ¬ Parallel P (parallelLineThrough A.1 (joinLine L hIB₁)) (joinLine L hOB₁) :=
    fun hpar ↦ not_parallel_two_rays L hOI hB₁
      ((parallel_parallelLineThrough A.1 (joinLine L hIB₁)).symm.trans hpar)
  let P₁ := interLine hnp₁
  let hnp₂ : ¬ Parallel P (parallelLineThrough P₁ (joinLine L hBB₁)) lOI :=
    fun hpar ↦ not_parallel_offLine_line L B.2 hB₁
      ((parallel_parallelLineThrough P₁ (joinLine L hBB₁)).symm.trans hpar)
  ⟨interLine hnp₂, interLine_mem_right hnp₂⟩

end GeometricAlgorithms

section SkewFieldConstruction

variable {P : Type*} (L : Type*) [Membership P L] [IsDesarguesAffinePlane P L]

/-- **Characterization of geometric addition via translations**:
for every `B₁ ∉ joinLine L hOI`, `(lineAddAux L hOI hB₁ A B).1` equals the image of `B.1` under
the unique translation mapping `O` to `A.1`. -/
theorem lineAddAux_eq_translation {O I : P} (hOI : O ≠ I) {B₁ : P}
    (hB₁ : B₁ ∉ joinLine L hOI) (A B : LinePoint L hOI) :
    (lineAddAux L hOI hB₁ A B).1 = (translationBetween (L := L) O A.1).pointEquiv B.1 := by
  dsimp only [lineAddAux]
  set τ := translationBetween (L := L) O A.1
  have hτ : IsTranslation τ := isTranslation_translationBetween O A.1
  have hτO : τ.pointEquiv O = A.1 := translationBetween_apply O A.1
  set lOI := joinLine L hOI
  have hOB₁ : O ≠ B₁ := line_ne_of_not_mem (left_mem_joinLine hOI) hB₁
  have hBB₁ : B.1 ≠ B₁ := line_ne_of_not_mem B.2 hB₁
  have hτB₁_mem₁ : τ.pointEquiv B₁ ∈ parallelLineThrough B₁ lOI := by
    by_cases hτ1 : τ = 1
    · rw [hτ1]; exact mem_parallelLineThrough B₁ lOI
    · have htr := hτ.parallel_trace hτ1 B₁ O
      have htrO : joinLine L ((hτ.2.resolve_left hτ1) O) = lOI := by
        refine eq_joinLine_of_mem _ ?_ (left_mem_joinLine hOI)
        rw [hτO]; exact A.2
      have hpar : Parallel P lOI (joinLine L ((hτ.2.resolve_left hτ1) B₁)) :=
        htrO ▸ htr.symm
      rw [← parallelLineThrough_unique (right_mem_joinLine _) hpar]
      exact left_mem_joinLine _
  have hτB₁_mem₂ : τ.pointEquiv B₁ ∈ parallelLineThrough A.1 (joinLine L hOB₁) := by
    have hm : τ.pointEquiv B₁ ∈ τ.lineEquiv (joinLine L hOB₁) :=
      τ.mem_iff.mpr (right_mem_joinLine hOB₁)
    have hpar : Parallel P (joinLine L hOB₁) (τ.lineEquiv (joinLine L hOB₁)) :=
      (hτ.1 (joinLine L hOB₁)).symm
    have hA_mem : A.1 ∈ τ.lineEquiv (joinLine L hOB₁) := by
      rw [← hτO]; exact τ.mem_iff.mpr (left_mem_joinLine hOB₁)
    exact parallelLineThrough_unique hA_mem hpar ▸ hm
  have hP₁ : τ.pointEquiv B₁ = interLine (not_parallel_parallelLineThrough
      (fun hpar ↦ not_parallel_offLine_line L (left_mem_joinLine hOI) hB₁ hpar.symm) B₁ A.1) :=
    interLine_unique _ hτB₁_mem₁ hτB₁_mem₂
  have hτB_mem₁ : τ.pointEquiv B.1 ∈ parallelLineThrough
      (interLine (not_parallel_parallelLineThrough
        (fun hpar ↦ not_parallel_offLine_line L (left_mem_joinLine hOI) hB₁ hpar.symm) B₁ A.1))
      (joinLine L hBB₁) := by
    rw [← hP₁]
    have hm : τ.pointEquiv B.1 ∈ τ.lineEquiv (joinLine L hBB₁) :=
      τ.mem_iff.mpr (left_mem_joinLine hBB₁)
    have hpar : Parallel P (joinLine L hBB₁) (τ.lineEquiv (joinLine L hBB₁)) :=
      (hτ.1 (joinLine L hBB₁)).symm
    have hB₁_mem : τ.pointEquiv B₁ ∈ τ.lineEquiv (joinLine L hBB₁) :=
      τ.mem_iff.mpr (right_mem_joinLine hBB₁)
    exact parallelLineThrough_unique hB₁_mem hpar ▸ hm
  have hτB_mem₂ : τ.pointEquiv B.1 ∈ lOI := by
    have hfix : τ.lineEquiv lOI = lOI :=
      (hτ.1 lOI).eq_of_mem (hτO ▸ τ.mem_iff.mpr (left_mem_joinLine hOI)) A.2
    rw [← hfix]
    exact τ.mem_iff.mpr B.2
  exact (interLine_unique _ hτB_mem₁ hτB_mem₂).symm

/-- **Independence of auxiliary point `B₁` for geometric addition** (lines 174–179). -/
theorem lineAddAux_indep {O I : P} (hOI : O ≠ I)
    {B₁ B₁' : P} (hB₁ : B₁ ∉ joinLine L hOI) (hB₁' : B₁' ∉ joinLine L hOI)
    (A B : LinePoint L hOI) :
    lineAddAux L hOI hB₁ A B = lineAddAux L hOI hB₁' A B :=
  Subtype.ext ((lineAddAux_eq_translation L hOI hB₁ A B).trans
    (lineAddAux_eq_translation L hOI hB₁' A B).symm)

/-- **Characterization of geometric multiplication by `O`**:
`O ·_{B₁} B = O` for every `B₁ ∉ joinLine L hOI` and `B ∈ joinLine L hOI`. -/
theorem lineMulAux_zero_left {O I : P} (hOI : O ≠ I) {B₁ : P}
    (hB₁ : B₁ ∉ joinLine L hOI) (B : LinePoint L hOI) :
    lineMulAux L hOI hB₁ (zeroPoint L hOI) B = zeroPoint L hOI := by
  ext
  dsimp only [lineMulAux, zeroPoint]
  set lOI := joinLine L hOI
  have hOB₁ : O ≠ B₁ := line_ne_of_not_mem (left_mem_joinLine hOI) hB₁
  have hIB₁ : I ≠ B₁ := line_ne_of_not_mem (right_mem_joinLine hOI) hB₁
  have hBB₁ : B.1 ≠ B₁ := line_ne_of_not_mem B.2 hB₁
  have hP₁ : interLine (fun hpar ↦ not_parallel_two_rays L hOI hB₁
      ((parallel_parallelLineThrough O (joinLine L hIB₁)).symm.trans hpar)) = O :=
    (interLine_unique _ (mem_parallelLineThrough O _) (left_mem_joinLine hOB₁)).symm
  refine (interLine_unique _ ?_ (left_mem_joinLine hOI)).symm
  rw [hP₁]
  exact mem_parallelLineThrough O (joinLine L hBB₁)

/-- **Characterization of geometric multiplication via central dilatations**:
for `A ≠ O` and every `B₁ ∉ joinLine L hOI`, `(lineMulAux L hOI hB₁ A B).1` equals the image
of `B.1` under the unique central dilatation fixing `O` and mapping `I` to `A.1`. -/
theorem lineMulAux_eq_centralDilatation {O I : P} (hOI : O ≠ I) {B₁ : P}
    (hB₁ : B₁ ∉ joinLine L hOI) {A : LinePoint L hOI} (hOA : O ≠ A.1) (B : LinePoint L hOI) :
    (lineMulAux L hOI hB₁ A B).1 = (centralDilatation (L := L) hOI hOA A.2).pointEquiv B.1 := by
  dsimp only [lineMulAux]
  set δ := centralDilatation (L := L) hOI hOA A.2
  have hδ : IsDilatation δ := isDilatation_centralDilatation hOI hOA A.2
  have hδO : δ.pointEquiv O = O := centralDilatation_apply_origin hOI hOA A.2
  have hδI : δ.pointEquiv I = A.1 := centralDilatation_apply_unit hOI hOA A.2
  set lOI := joinLine L hOI
  have hOB₁ : O ≠ B₁ := line_ne_of_not_mem (left_mem_joinLine hOI) hB₁
  have hIB₁ : I ≠ B₁ := line_ne_of_not_mem (right_mem_joinLine hOI) hB₁
  have hBB₁ : B.1 ≠ B₁ := line_ne_of_not_mem B.2 hB₁
  have hδB₁_mem₁ : δ.pointEquiv B₁ ∈ parallelLineThrough A.1 (joinLine L hIB₁) := by
    have hm : δ.pointEquiv B₁ ∈ δ.lineEquiv (joinLine L hIB₁) :=
      δ.mem_iff.mpr (right_mem_joinLine hIB₁)
    have hpar : Parallel P (joinLine L hIB₁) (δ.lineEquiv (joinLine L hIB₁)) :=
      (hδ (joinLine L hIB₁)).symm
    have hA_mem : A.1 ∈ δ.lineEquiv (joinLine L hIB₁) := by
      rw [← hδI]; exact δ.mem_iff.mpr (left_mem_joinLine hIB₁)
    exact parallelLineThrough_unique hA_mem hpar ▸ hm
  have hδB₁_mem₂ : δ.pointEquiv B₁ ∈ joinLine L hOB₁ := by
    have hfix := hδ.lineEquiv_joinLine_eq_of_fix_left hOB₁ hδO
    rw [← hfix]
    exact δ.mem_iff.mpr (right_mem_joinLine hOB₁)
  have hP₁ : δ.pointEquiv B₁ = interLine (fun hpar ↦ not_parallel_two_rays L hOI hB₁
      ((parallel_parallelLineThrough A.1 (joinLine L hIB₁)).symm.trans hpar)) :=
    interLine_unique _ hδB₁_mem₁ hδB₁_mem₂
  have hδB_mem₁ : δ.pointEquiv B.1 ∈ parallelLineThrough
      (interLine (fun hpar ↦ not_parallel_two_rays L hOI hB₁
        ((parallel_parallelLineThrough A.1 (joinLine L hIB₁)).symm.trans hpar)))
      (joinLine L hBB₁) := by
    rw [← hP₁]
    have hm : δ.pointEquiv B.1 ∈ δ.lineEquiv (joinLine L hBB₁) :=
      δ.mem_iff.mpr (left_mem_joinLine hBB₁)
    have hpar : Parallel P (joinLine L hBB₁) (δ.lineEquiv (joinLine L hBB₁)) :=
      (hδ (joinLine L hBB₁)).symm
    have hB₁_mem : δ.pointEquiv B₁ ∈ δ.lineEquiv (joinLine L hBB₁) :=
      δ.mem_iff.mpr (right_mem_joinLine hBB₁)
    exact parallelLineThrough_unique hB₁_mem hpar ▸ hm
  have hδB_mem₂ : δ.pointEquiv B.1 ∈ lOI := by
    have hfix := hδ.lineEquiv_joinLine_eq_of_fix_left hOI hδO
    have hm : δ.pointEquiv B.1 ∈ δ.lineEquiv (joinLine L hOI) := δ.mem_iff.mpr B.2
    rwa [hfix] at hm
  exact (interLine_unique _ hδB_mem₁ hδB_mem₂).symm

/-- **Independence of auxiliary point `B₁` for geometric multiplication** (lines 181–186). -/
theorem lineMulAux_indep {O I : P} (hOI : O ≠ I)
    {B₁ B₁' : P} (hB₁ : B₁ ∉ joinLine L hOI) (hB₁' : B₁' ∉ joinLine L hOI)
    (A B : LinePoint L hOI) :
    lineMulAux L hOI hB₁ A B = lineMulAux L hOI hB₁' A B := by
  by_cases hOA : O = A.1
  · have hA0 : A = zeroPoint L hOI := Subtype.ext hOA.symm
    rw [hA0, lineMulAux_zero_left, lineMulAux_zero_left]
  · exact Subtype.ext ((lineMulAux_eq_centralDilatation L hOI hB₁ hOA B).trans
      (lineMulAux_eq_centralDilatation L hOI hB₁' hOA B).symm)

lemma translationBetween_mem_line {O I : P} (hOI : O ≠ I)
    (A B : LinePoint L hOI) :
    (translationBetween (L := L) O A.1).pointEquiv B.1 ∈ joinLine L hOI := by
  obtain ⟨B₁, hB₁⟩ := exists_point_not_mem (joinLine L hOI)
  rw [← lineAddAux_eq_translation L hOI hB₁ A B]
  exact (lineAddAux L hOI hB₁ A B).2

lemma centralDilatation_mem_line {O I : P} (hOI : O ≠ I)
    {A : LinePoint L hOI} (hOA : O ≠ A.1) (B : LinePoint L hOI) :
    (centralDilatation (L := L) hOI hOA A.2).pointEquiv B.1 ∈ joinLine L hOI := by
  obtain ⟨B₁, hB₁⟩ := exists_point_not_mem (joinLine L hOI)
  rw [← lineMulAux_eq_centralDilatation L hOI hB₁ hOA B]
  exact (lineMulAux L hOI hB₁ A B).2

end SkewFieldConstruction

end Papers.arxiv_2209_02636

end

@[expose] public section

namespace Papers.arxiv_2209_02636

open Configuration

section ExposedOperations

variable {P : Type*} (L : Type*) [Membership P L] [IsDesarguesAffinePlane P L]

/-- Intrinsic geometric addition on `LinePoint L hOI` (independent of auxiliary point `B₁`). -/
noncomputable def lineAdd {O I : P} (hOI : O ≠ I) (A B : LinePoint L hOI) :
    LinePoint L hOI :=
  ⟨(translationBetween (L := L) O A.1).pointEquiv B.1, translationBetween_mem_line L hOI A B⟩

@[simp] lemma lineAdd_val {O I : P} (hOI : O ≠ I) (A B : LinePoint L hOI) :
    (lineAdd L hOI A B).1 = (translationBetween (L := L) O A.1).pointEquiv B.1 := rfl

/-- `lineAdd` agrees with `lineAddAux` for any auxiliary point `B₁ ∉ joinLine L hOI`. -/
theorem lineAdd_eq_lineAddAux {O I : P} (hOI : O ≠ I) {B₁ : P}
    (hB₁ : B₁ ∉ joinLine L hOI) (A B : LinePoint L hOI) :
    lineAdd L hOI A B = lineAddAux L hOI hB₁ A B :=
  Subtype.ext (lineAddAux_eq_translation L hOI hB₁ A B).symm

/-- Intrinsic geometric multiplication on `LinePoint L hOI`
(independent of auxiliary point `B₁`). -/
noncomputable def lineMul {O I : P} (hOI : O ≠ I) (A B : LinePoint L hOI) :
    LinePoint L hOI :=
  by classical
     exact if hOA : O = A.1 then zeroPoint L hOI
           else ⟨(centralDilatation (L := L) hOI hOA A.2).pointEquiv B.1,
                 centralDilatation_mem_line L hOI hOA B⟩

end ExposedOperations

end Papers.arxiv_2209_02636

end

public section

namespace Papers.arxiv_2209_02636

open Configuration

section SkewFieldConstruction

variable {P : Type*} (L : Type*) [Membership P L] [IsDesarguesAffinePlane P L]

/-- `lineMul` agrees with `lineMulAux` for any auxiliary point `B₁ ∉ joinLine L hOI`. -/
theorem lineMul_eq_lineMulAux {O I : P} (hOI : O ≠ I) {B₁ : P}
    (hB₁ : B₁ ∉ joinLine L hOI) (A B : LinePoint L hOI) :
    lineMul L hOI A B = lineMulAux L hOI hB₁ A B := by
  classical
  simp only [lineMul]
  split_ifs with hOA
  · have hA0 : A = zeroPoint L hOI := Subtype.ext hOA.symm
    rw [hA0, lineMulAux_zero_left]
  · exact Subtype.ext (lineMulAux_eq_centralDilatation L hOI hB₁ hOA B).symm

/-- Geometric negation `-A` on `LinePoint L hOI`, given by the inverse translation `τ_A⁻¹(O)`. -/
noncomputable def lineNeg {O I : P} (hOI : O ≠ I) (A : LinePoint L hOI) : LinePoint L hOI :=
  ⟨(translationBetween (L := L) O A.1).pointEquiv.symm O, by
    have hinv : (translationBetween (L := L) O A.1)⁻¹ = translationBetween (L := L) A.1 O :=
      translationBetween_inv O A.1
    have hmem : (translationBetween (L := L) A.1 O).pointEquiv O ∈ joinLine L hOI := by
      set τAO := translationBetween (L := L) A.1 O
      have hO_im : O ∈ τAO.lineEquiv (joinLine L hOI) := by
        have hmA := τAO.mem_iff.mpr A.2
        rwa [translationBetween_apply A.1 O] at hmA
      have hfix : τAO.lineEquiv (joinLine L hOI) = joinLine L hOI :=
        ((isTranslation_translationBetween (L := L) A.1 O).1 (joinLine L hOI)).eq_of_mem
          hO_im (left_mem_joinLine hOI)
      have hm := τAO.mem_iff.mpr (left_mem_joinLine hOI)
      rwa [hfix] at hm
    have heq_pt : (translationBetween (L := L) O A.1).pointEquiv.symm O =
        (translationBetween (L := L) A.1 O).pointEquiv O :=
      congrArg (fun g : Collineation P L ↦ g.pointEquiv O) hinv
    exact heq_pt.symm ▸ hmem⟩

/-- Geometric multiplicative inverse `A⁻¹` on `LinePoint L hOI`, given by `δ_A⁻¹(I)` for `A ≠ O`
and `O` for `A = O`. -/
noncomputable def lineInv {O I : P} (hOI : O ≠ I) (A : LinePoint L hOI) : LinePoint L hOI :=
  by classical
     exact if hOA : O = A.1 then zeroPoint L hOI
           else ⟨(centralDilatation (L := L) hOI hOA A.2).pointEquiv.symm I, by
             set δ := centralDilatation (L := L) hOI hOA A.2
             have hδ := isDilatation_centralDilatation (L := L) hOI hOA A.2
             have hδO := centralDilatation_apply_origin (L := L) hOI hOA A.2
             have hfix := hδ.lineEquiv_joinLine_eq_of_fix_left hOI hδO
             have hm : δ.pointEquiv (δ.pointEquiv.symm I) ∈ δ.lineEquiv (joinLine L hOI) := by
               rw [Equiv.apply_symm_apply, hfix]; exact right_mem_joinLine hOI
             exact δ.mem_iff.mp hm⟩

private lemma translationBetween_eq_of_lineAdd {O I : P} (hOI : O ≠ I)
    (A B : LinePoint L hOI) :
    translationBetween (L := L) O (lineAdd L hOI A B).1 =
      translationBetween (L := L) O A.1 * translationBetween (L := L) O B.1 := by
  refine (existsUnique_translation (L := L) O (lineAdd L hOI A B).1).unique
    (existsUnique_translation (L := L) O (lineAdd L hOI A B).1).choose_spec.1 ?_
  refine ⟨(isTranslation_translationBetween O A.1).mul (isTranslation_translationBetween O B.1), ?_⟩
  simp [lineAdd]

private lemma centralDilatation_eq_of_lineMul {O I : P} (hOI : O ≠ I)
    {A B : LinePoint L hOI} (hOA : O ≠ A.1) (hOB : O ≠ B.1)
    (hOAB : O ≠ (lineMul L hOI A B).1) :
    centralDilatation (L := L) hOI hOAB (lineMul L hOI A B).2 =
      centralDilatation (L := L) hOI hOA A.2 * centralDilatation (L := L) hOI hOB B.2 := by
  refine (existsUnique_centralDilatation (L := L) hOI hOAB (lineMul L hOI A B).2).unique
    (existsUnique_centralDilatation (L := L) hOI hOAB (lineMul L hOI A B).2).choose_spec.1 ?_
  refine ⟨(isDilatation_centralDilatation hOI hOA A.2).mul
      (isDilatation_centralDilatation hOI hOB B.2), ?_, ?_⟩
  · simp
  · simp [lineMul, hOA]

/-- A translation whose trace lies in direction `d` maps every point `Z`
onto `parallelThrough Z d`. -/
lemma translationBetween_mem_parallelThrough {d : Direction P L} {X Y : P}
    (hdir : Y ∈ parallelThrough X d) (Z : P) :
    (translationBetween (L := L) X Y).pointEquiv Z ∈ parallelThrough Z d := by
  set τ := translationBetween (L := L) X Y
  by_cases hτ1 : τ = 1
  · rw [hτ1]; exact mem_parallelThrough Z d
  · have hτ := isTranslation_translationBetween (L := L) X Y
    have hXY : Y ≠ X := by
      have h0 := (hτ.2.resolve_left hτ1) X
      rwa [translationBetween_apply X Y] at h0
    have htr := hτ.parallel_trace hτ1 Z X
    have htrX : joinLine L ((hτ.2.resolve_left hτ1) X) = parallelThrough X d := by
      refine (eq_parallelThrough_iff (L := L)).mpr ⟨right_mem_joinLine _, ?_⟩
      have hY_mem : Y ∈ joinLine L ((hτ.2.resolve_left hτ1) X) := by
        have hm := left_mem_joinLine (L := L) ((hτ.2.resolve_left hτ1) X)
        simpa only [translationBetween_apply] using hm
      have hl' := eq_joinLine_of_mem hXY hY_mem (right_mem_joinLine _)
      have hl'' := eq_joinLine_of_mem hXY hdir (mem_parallelThrough X d)
      rw [← hl', hl'', directionOf_parallelThrough]
    have hpar : Parallel P (joinLine L ((hτ.2.resolve_left hτ1) Z)) (parallelThrough X d) :=
      htrX ▸ htr
    have hdirZ : directionOf P (joinLine L ((hτ.2.resolve_left hτ1) Z)) = d :=
      (directionOf_eq_iff.mpr hpar).trans (directionOf_parallelThrough X d)
    have hlZ : joinLine L ((hτ.2.resolve_left hτ1) Z) = parallelThrough Z d :=
      (eq_parallelThrough_iff (L := L)).mpr ⟨right_mem_joinLine _, hdirZ⟩
    rw [← hlZ]
    exact left_mem_joinLine _

private lemma mem_parallelThrough_symm {d : Direction P L} {p q : P}
    (h : q ∈ parallelThrough p d) : p ∈ parallelThrough q d := by
  have heq : parallelThrough p d = parallelThrough q d :=
    (eq_parallelThrough_iff (L := L)).mpr ⟨h, directionOf_parallelThrough (L := L) p d⟩
  rw [← heq]; exact mem_parallelThrough p d

lemma mem_joinLine_of_eq {l : L} {O I p : P} (hOI : O ≠ I)
    (hl : joinLine L hOI = l) (hp : p ∈ l) : p ∈ joinLine L hOI :=
  hl.symm ▸ hp

lemma mem_line_of_joinLine_eq {l : L} {O I p : P} (hOI : O ≠ I)
    (hl : joinLine L hOI = l) (hp : p ∈ joinLine L hOI) : p ∈ l :=
  hl ▸ hp

/-- Parallel projection between two lines preserves geometric addition. -/
theorem parallelProj_preserves_lineAdd {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {O I : P} (hOI : O ≠ I) (hO : O ∈ l₁) (hI : I ∈ l₁)
    (A B : LinePoint L hOI) :
    let π := parallelProjEquiv hd₁ hd₂
    have hl₁ : joinLine L hOI = l₁ := eq_joinLine_of_mem hOI hO hI
    let O' : P := (π ⟨O, hO⟩).1
    let I' : P := (π ⟨I, hI⟩).1
    have hO'I' : O' ≠ I' := fun e ↦ hOI (congrArg Subtype.val (π.injective (Subtype.ext e)))
    have hl₂ : joinLine L hO'I' = l₂ :=
      eq_joinLine_of_mem hO'I' (π ⟨O, hO⟩).2 (π ⟨I, hI⟩).2
    let mapPt : LinePoint L hOI → LinePoint L hO'I' :=
      fun X ↦ ⟨(π ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩).1,
        mem_joinLine_of_eq L hO'I' hl₂ (π ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩).2⟩
    mapPt (lineAdd L hOI A B) = lineAdd L hO'I' (mapPt A) (mapPt B) := by
  intro π hl₁ O' I' hO'I' hl₂ mapPt
  ext
  set C := lineAdd L hOI A B
  set C' := lineAdd L hO'I' (mapPt A) (mapPt B)
  have hO_dir : O' ∈ parallelThrough O d :=
    mem_parallelThrough_parallelProjEquiv hd₁ hd₂ ⟨O, hO⟩
  have hA_dir : (mapPt A).1 ∈ parallelThrough A.1 d :=
    mem_parallelThrough_parallelProjEquiv hd₁ hd₂ ⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩
  have hB_dir : (mapPt B).1 ∈ parallelThrough B.1 d :=
    mem_parallelThrough_parallelProjEquiv hd₁ hd₂ ⟨B.1, mem_line_of_joinLine_eq L hOI hl₁ B.2⟩
  set τO := translationBetween (L := L) O O'
  set τA := translationBetween (L := L) A.1 (mapPt A).1
  set τB := translationBetween (L := L) B.1 (mapPt B).1
  set σA := translationBetween (L := L) O A.1
  set σA' := translationBetween (L := L) O' (mapPt A).1
  have hσA'_eq : σA' = τA * σA * τO⁻¹ := by
    refine (existsUnique_translation (L := L) O' (mapPt A).1).unique
      (existsUnique_translation (L := L) O' (mapPt A).1).choose_spec.1 ?_
    refine ⟨((isTranslation_translationBetween _ _).mul
      (isTranslation_translationBetween _ _)).mul
      (isTranslation_translationBetween _ _).inv, ?_⟩
    simp [τA, σA, τO]
  have hC'_eq : C'.1 = (τA * τO⁻¹ * τB).pointEquiv C.1 := by
    have h1 : C'.1 = σA'.pointEquiv (mapPt B).1 := rfl
    have h2 : (mapPt B).1 = τB.pointEquiv B.1 :=
      (translationBetween_apply B.1 (mapPt B).1).symm
    have h3 : C.1 = σA.pointEquiv B.1 := rfl
    have hcomm : τA * σA * τO⁻¹ * τB = τA * τO⁻¹ * (σA * τB) := by
      calc τA * σA * τO⁻¹ * τB = τA * (σA * τO⁻¹) * τB := by simp [mul_assoc]
        _ = τA * (τO⁻¹ * σA) * τB := by
          rw [translationBetween_inv, translationBetween_comm O A.1 O' O]
        _ = τA * τO⁻¹ * (σA * τB) := by simp [mul_assoc]
    have hcomm4 : σA * τB = τB * σA := translationBetween_comm O A.1 B.1 (mapPt B).1
    calc C'.1 = σA'.pointEquiv (mapPt B).1 := h1
      _ = (τA * σA * τO⁻¹).pointEquiv (τB.pointEquiv B.1) := by rw [h2, hσA'_eq]
      _ = (τA * σA * τO⁻¹ * τB).pointEquiv B.1 := rfl
      _ = (τA * τO⁻¹ * (σA * τB)).pointEquiv B.1 := by rw [hcomm]
      _ = (τA * τO⁻¹ * (τB * σA)).pointEquiv B.1 := by rw [hcomm4]
      _ = (τA * τO⁻¹ * τB).pointEquiv (σA.pointEquiv B.1) := rfl
      _ = (τA * τO⁻¹ * τB).pointEquiv C.1 := by rw [← h3]
  have hmem₁ : τB.pointEquiv C.1 ∈ parallelThrough C.1 d :=
    translationBetween_mem_parallelThrough L hB_dir C.1
  have hmem₂ : (τO⁻¹).pointEquiv (τB.pointEquiv C.1) ∈ parallelThrough C.1 d := by
    have hdirO' : O ∈ parallelThrough O' d := mem_parallelThrough_symm L hO_dir
    rw [translationBetween_inv]
    have hstep := translationBetween_mem_parallelThrough L hdirO' (τB.pointEquiv C.1)
    have hline : parallelThrough (τB.pointEquiv C.1) d = parallelThrough C.1 d :=
      (eq_parallelThrough_iff (L := L)).mpr
        ⟨mem_parallelThrough_symm L hmem₁, directionOf_parallelThrough (L := L) _ d⟩
    rwa [hline] at hstep
  have hmem₃ : τA.pointEquiv ((τO⁻¹).pointEquiv (τB.pointEquiv C.1)) ∈ parallelThrough C.1 d := by
    have hstep := translationBetween_mem_parallelThrough L hA_dir
      ((τO⁻¹).pointEquiv (τB.pointEquiv C.1))
    have hline : parallelThrough ((τO⁻¹).pointEquiv (τB.pointEquiv C.1)) d =
        parallelThrough C.1 d :=
      (eq_parallelThrough_iff (L := L)).mpr
        ⟨mem_parallelThrough_symm L hmem₂, directionOf_parallelThrough (L := L) _ d⟩
    rwa [hline] at hstep
  have hC'_dir : C'.1 ∈ parallelThrough C.1 d := by
    rw [hC'_eq]
    simpa [Collineation.mul_pointEquiv] using hmem₃
  have hC'_l₂ : C'.1 ∈ l₂ := mem_line_of_joinLine_eq L hO'I' hl₂ C'.2
  have hπC : (π ⟨C.1, mem_line_of_joinLine_eq L hOI hl₁ C.2⟩ : {p : P // p ∈ l₂}) =
      ⟨C'.1, hC'_l₂⟩ :=
    ((eq_parallelProjMap_iff hd₂).mpr hC'_dir).symm
  exact congrArg (Subtype.val : {p : P // p ∈ l₂} → P) hπC

end SkewFieldConstruction

section SkewFieldAlgebra

variable {P L : Type*} [Membership P L] [IsDesarguesAffinePlane P L]

noncomputable instance instZeroLinePoint {O I : P} (hOI : O ≠ I) : Zero (LinePoint L hOI) :=
  ⟨zeroPoint L hOI⟩

noncomputable instance instOneLinePoint {O I : P} (hOI : O ≠ I) : One (LinePoint L hOI) :=
  ⟨unitPoint L hOI⟩

noncomputable instance instAddLinePoint {O I : P} (hOI : O ≠ I) : Add (LinePoint L hOI) :=
  ⟨lineAdd L hOI⟩

noncomputable instance instNegLinePoint {O I : P} (hOI : O ≠ I) : Neg (LinePoint L hOI) :=
  ⟨lineNeg L hOI⟩

noncomputable instance instMulLinePoint {O I : P} (hOI : O ≠ I) : Mul (LinePoint L hOI) :=
  ⟨lineMul L hOI⟩

noncomputable instance instInvLinePoint {O I : P} (hOI : O ≠ I) : Inv (LinePoint L hOI) :=
  ⟨lineInv L hOI⟩

@[simp] lemma zero_eq_zeroPoint {O I : P} (hOI : O ≠ I) :
    (0 : LinePoint L hOI) = zeroPoint L hOI := rfl

@[simp] lemma one_eq_unitPoint {O I : P} (hOI : O ≠ I) :
    (1 : LinePoint L hOI) = unitPoint L hOI := rfl

@[simp] lemma add_eq_lineAdd {O I : P} (hOI : O ≠ I) (A B : LinePoint L hOI) :
    A + B = lineAdd L hOI A B := rfl

@[simp] lemma neg_eq_lineNeg {O I : P} (hOI : O ≠ I) (A : LinePoint L hOI) :
    -A = lineNeg L hOI A := rfl

@[simp] lemma mul_eq_lineMul {O I : P} (hOI : O ≠ I) (A B : LinePoint L hOI) :
    A * B = lineMul L hOI A B := rfl

@[simp] lemma inv_eq_lineInv {O I : P} (hOI : O ≠ I) (A : LinePoint L hOI) :
    A⁻¹ = lineInv L hOI A := rfl

/-- Additive commutative group structure on `LinePoint L hOI`. -/
noncomputable instance instAddCommGroupLinePoint {O I : P} (hOI : O ≠ I) :
    AddCommGroup (LinePoint L hOI) where
  add := lineAdd L hOI
  zero := zeroPoint L hOI
  neg := lineNeg L hOI
  add_assoc A B C := by
    ext
    change (translationBetween (L := L) O (lineAdd L hOI A B).1).pointEquiv C.1 =
      (translationBetween (L := L) O A.1).pointEquiv
        ((translationBetween (L := L) O B.1).pointEquiv C.1)
    rw [translationBetween_eq_of_lineAdd]
    rfl
  zero_add A := by
    ext
    change (translationBetween (L := L) O O).pointEquiv A.1 = A.1
    simp
  add_zero A := by
    ext
    change (translationBetween (L := L) O A.1).pointEquiv O = A.1
    simp
  neg_add_cancel A := by
    ext
    change (translationBetween (L := L) O (lineNeg L hOI A).1).pointEquiv A.1 = O
    have hneg : translationBetween (L := L) O (lineNeg L hOI A).1 =
        (translationBetween (L := L) O A.1)⁻¹ := by
      refine (existsUnique_translation (L := L) O (lineNeg L hOI A).1).unique
        (existsUnique_translation (L := L) O (lineNeg L hOI A).1).choose_spec.1 ?_
      exact ⟨(isTranslation_translationBetween O A.1).inv, rfl⟩
    rw [hneg]
    simp
  add_comm A B := by
    ext
    have h1 : (lineAdd L hOI A B).1 =
        (translationBetween (L := L) O A.1 * translationBetween (L := L) O B.1).pointEquiv O := by
      simp [lineAdd]
    have h2 : (lineAdd L hOI B A).1 =
        (translationBetween (L := L) O B.1 * translationBetween (L := L) O A.1).pointEquiv O := by
      simp [lineAdd]
    change (lineAdd L hOI A B).1 = (lineAdd L hOI B A).1
    rw [h1, h2, translationBetween_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec

private lemma lineMul_zero_left_val {O I : P} (hOI : O ≠ I) (B : LinePoint L hOI) :
    (lineMul L hOI (zeroPoint L hOI) B).1 = O := by
  classical
  simp [lineMul, zeroPoint]

@[simp] lemma lineMul_zero_left {O I : P} (hOI : O ≠ I) (B : LinePoint L hOI) :
    lineMul L hOI (zeroPoint L hOI) B = zeroPoint L hOI :=
  Subtype.ext (lineMul_zero_left_val hOI B)

lemma lineMul_of_ne_zero_val {O I : P} (hOI : O ≠ I)
    {A : LinePoint L hOI} (hOA : O ≠ A.1) (B : LinePoint L hOI) :
    (lineMul L hOI A B).1 = (centralDilatation (L := L) hOI hOA A.2).pointEquiv B.1 := by
  obtain ⟨B₁, hB₁⟩ := exists_point_not_mem (joinLine L hOI)
  rw [lineMul_eq_lineMulAux L hOI hB₁ A B, lineMulAux_eq_centralDilatation L hOI hB₁ hOA B]

/-- **The Skew-Field Theorem** (Section 1, line 197):
for any two distinct points `O ≠ I` in a Desargues affine plane `(P, L)`, the line `ℓ^{OI}`
equipped with geometric addition and multiplication forms a skew field (`DivisionRing`). -/
noncomputable instance instDivisionRingLinePoint {O I : P} (hOI : O ≠ I) :
    DivisionRing (LinePoint L hOI) where
  toAddCommGroup := instAddCommGroupLinePoint hOI
  mul := lineMul L hOI
  one := unitPoint L hOI
  inv := lineInv L hOI
  mul_assoc A B C := by
    ext
    change (lineMul L hOI (lineMul L hOI A B) C).1 = (lineMul L hOI A (lineMul L hOI B C)).1
    by_cases hOA : O = A.1
    · have hA0 : A = zeroPoint L hOI := Subtype.ext hOA.symm
      have h0B : lineMul L hOI (zeroPoint L hOI) B = zeroPoint L hOI :=
        Subtype.ext (lineMul_zero_left_val hOI B)
      rw [hA0, h0B, lineMul_zero_left_val, lineMul_zero_left_val]
    by_cases hOB : O = B.1
    · have hB0 : B = zeroPoint L hOI := Subtype.ext hOB.symm
      have hAB0 : lineMul L hOI A B = zeroPoint L hOI := by
        ext
        rw [lineMul_of_ne_zero_val hOI hOA B, ← hOB]
        exact centralDilatation_apply_origin hOI hOA A.2
      have hBC0 : lineMul L hOI B C = zeroPoint L hOI := by
        ext; rw [hB0, lineMul_zero_left_val]; rfl
      rw [hAB0, hBC0, lineMul_zero_left_val, lineMul_of_ne_zero_val hOI hOA]
      exact (centralDilatation_apply_origin hOI hOA A.2).symm
    by_cases hOC : O = C.1
    · have hC0 : C = zeroPoint L hOI := Subtype.ext hOC.symm
      rw [hC0]
      have hBC0 : lineMul L hOI B (zeroPoint L hOI) = zeroPoint L hOI := by
        ext
        rw [lineMul_of_ne_zero_val hOI hOB]
        exact centralDilatation_apply_origin hOI hOB B.2
      rw [hBC0, lineMul_of_ne_zero_val hOI hOA (zeroPoint L hOI)]
      change (lineMul L hOI (lineMul L hOI A B) (zeroPoint L hOI)).1 =
        (centralDilatation (L := L) hOI hOA A.2).pointEquiv O
      rw [centralDilatation_apply_origin hOI hOA A.2]
      by_cases hOAB : O = (lineMul L hOI A B).1
      · have hAB0 : lineMul L hOI A B = zeroPoint L hOI := Subtype.ext hOAB.symm
        rw [hAB0, lineMul_zero_left_val]
      · rw [lineMul_of_ne_zero_val hOI hOAB (zeroPoint L hOI)]
        exact centralDilatation_apply_origin hOI hOAB (lineMul L hOI A B).2
    have hOAB : O ≠ (lineMul L hOI A B).1 := by
      rw [lineMul_of_ne_zero_val hOI hOA B]
      intro e
      have hinj := (centralDilatation (L := L) hOI hOA A.2).pointEquiv.injective
      have hO : (centralDilatation (L := L) hOI hOA A.2).pointEquiv O = O :=
        centralDilatation_apply_origin hOI hOA A.2
      exact hOB (hinj (hO.trans e))
    rw [lineMul_of_ne_zero_val hOI hOAB C, lineMul_of_ne_zero_val hOI hOA (lineMul L hOI B C),
      lineMul_of_ne_zero_val hOI hOB C, centralDilatation_eq_of_lineMul L hOI hOA hOB hOAB]
    rfl
  one_mul A := by
    classical
    ext
    change (lineMul L hOI (unitPoint L hOI) A).1 = A.1
    simp [lineMul, unitPoint, hOI]
  mul_one A := by
    ext
    change (lineMul L hOI A (unitPoint L hOI)).1 = A.1
    by_cases hOA : O = A.1
    · have hA0 : A = zeroPoint L hOI := Subtype.ext hOA.symm
      rw [hA0, lineMul_zero_left_val]; rfl
    · rw [lineMul_of_ne_zero_val hOI hOA]
      exact centralDilatation_apply_unit hOI hOA A.2
  zero_mul A := by
    ext; exact lineMul_zero_left_val hOI A
  mul_zero A := by
    ext
    change (lineMul L hOI A (zeroPoint L hOI)).1 = O
    by_cases hOA : O = A.1
    · have hA0 : A = zeroPoint L hOI := Subtype.ext hOA.symm
      rw [hA0, lineMul_zero_left_val]
    · rw [lineMul_of_ne_zero_val hOI hOA]
      exact centralDilatation_apply_origin hOI hOA A.2
  left_distrib A B C := by
    ext
    change (lineMul L hOI A (lineAdd L hOI B C)).1 =
      (lineAdd L hOI (lineMul L hOI A B) (lineMul L hOI A C)).1
    by_cases hOA : O = A.1
    · have hA0 : A = zeroPoint L hOI := Subtype.ext hOA.symm
      have h0X : ∀ X : LinePoint L hOI,
          lineMul L hOI (zeroPoint L hOI) X = zeroPoint L hOI :=
        fun X ↦ Subtype.ext (lineMul_zero_left_val hOI X)
      rw [hA0, h0X, h0X, h0X]
      change O = (translationBetween (L := L) O O).pointEquiv O
      simp
    set δ := centralDilatation (L := L) hOI hOA A.2
    have hδ : IsDilatation δ := isDilatation_centralDilatation hOI hOA A.2
    have hδO : δ.pointEquiv O = O := centralDilatation_apply_origin hOI hOA A.2
    have hδO_symm : δ.pointEquiv.symm O = O := δ.pointEquiv.symm_apply_eq.mpr hδO.symm
    have hconj : δ * translationBetween (L := L) O B.1 * δ⁻¹ =
        translationBetween (L := L) O (δ.pointEquiv B.1) := by
      refine (existsUnique_translation (L := L) O (δ.pointEquiv B.1)).unique ?_
        (existsUnique_translation (L := L) O (δ.pointEquiv B.1)).choose_spec.1
      refine ⟨(isTranslation_translationBetween O B.1).conj δ, ?_⟩
      change δ.pointEquiv ((translationBetween (L := L) O B.1).pointEquiv (δ.pointEquiv.symm O)) = _
      rw [hδO_symm, translationBetween_apply]
    have hstep := congrArg (fun g : Collineation P L ↦ g.pointEquiv (δ.pointEquiv C.1)) hconj
    rw [lineMul_of_ne_zero_val hOI hOA (lineAdd L hOI B C)]
    change δ.pointEquiv ((translationBetween (L := L) O B.1).pointEquiv C.1) =
      (translationBetween (L := L) O (lineMul L hOI A B).1).pointEquiv (lineMul L hOI A C).1
    rw [lineMul_of_ne_zero_val hOI hOA B, lineMul_of_ne_zero_val hOI hOA C]
    simpa [δ, Collineation.mul_pointEquiv, Collineation.inv_pointEquiv] using hstep
  right_distrib A B C := by
    by_cases hOC : O = C.1
    · have hC0 : C = zeroPoint L hOI := Subtype.ext hOC.symm
      rw [hC0]
      ext
      change (lineMul L hOI (lineAdd L hOI A B) (zeroPoint L hOI)).1 =
        (lineAdd L hOI (lineMul L hOI A (zeroPoint L hOI))
          (lineMul L hOI B (zeroPoint L hOI))).1
      have hmz : ∀ X : LinePoint L hOI, lineMul L hOI X (zeroPoint L hOI) = zeroPoint L hOI := by
        intro X
        ext
        by_cases hOX : O = X.1
        · have hX0 : X = zeroPoint L hOI := Subtype.ext hOX.symm
          rw [hX0, lineMul_zero_left_val]; rfl
        · rw [lineMul_of_ne_zero_val hOI hOX]
          exact centralDilatation_apply_origin hOI hOX X.2
      rw [hmz, hmz, hmz]
      change O = (translationBetween (L := L) O O).pointEquiv O
      simp
    obtain ⟨B₁, hB₁⟩ := exists_point_not_mem (joinLine L hOI)
    have hOB₁ : O ≠ B₁ := line_ne_of_not_mem (left_mem_joinLine hOI) hB₁
    have hIB₁ : I ≠ B₁ := line_ne_of_not_mem (right_mem_joinLine hOI) hB₁
    have hCB₁ : C.1 ≠ B₁ := line_ne_of_not_mem C.2 hB₁
    let d₁ := directionOf P (joinLine L hIB₁)
    let d₂ := directionOf P (joinLine L hCB₁)
    have hd₁_OI : d₁ ≠ directionOf P (joinLine L hOI) := fun h ↦
      not_parallel_offLine_line L (right_mem_joinLine (L := L) hOI) hB₁ (directionOf_eq_iff.mp h)
    have hd₁_OB₁ : d₁ ≠ directionOf P (joinLine L hOB₁) := fun h ↦
      not_parallel_two_rays L hOI hB₁ (directionOf_eq_iff.mp h)
    have hd₂_OB₁ : d₂ ≠ directionOf P (joinLine L hOB₁) := by
      intro h
      have hpar : Parallel P (joinLine L hCB₁) (joinLine L hOB₁) := directionOf_eq_iff.mp h
      have heq : joinLine L hCB₁ = joinLine L hOB₁ :=
        hpar.eq_of_mem (right_mem_joinLine hCB₁) (right_mem_joinLine hOB₁)
      have hne_l : joinLine L hOI ≠ joinLine L hOB₁ :=
        fun e ↦ not_parallel_offLine_line L (left_mem_joinLine hOI) hB₁ (e ▸ Parallel.refl _)
      exact hOC (PartialLinear.eq_of_ne_line hne_l
        (left_mem_joinLine (L := L) hOI) C.2 (left_mem_joinLine (L := L) hOB₁)
        (heq ▸ left_mem_joinLine hCB₁))
    have hd₂_OI : d₂ ≠ directionOf P (joinLine L hOI) := fun h ↦
      not_parallel_offLine_line L C.2 hB₁ (directionOf_eq_iff.mp h)
    let π₁ := parallelProjEquiv hd₁_OI hd₁_OB₁
    let π₂ := parallelProjEquiv hd₂_OB₁ hd₂_OI
    have hmul_eq : ∀ X : LinePoint L hOI,
        lineMul L hOI X C = π₂ (π₁ X) := fun X ↦ by
      rw [lineMul_eq_lineMulAux L hOI hB₁ X C]
      let hnp₁ : ¬ Parallel P (parallelLineThrough X.1 (joinLine L hIB₁)) (joinLine L hOB₁) :=
        fun hpar ↦ not_parallel_two_rays L hOI hB₁
          ((parallel_parallelLineThrough X.1 (joinLine L hIB₁)).symm.trans hpar)
      let P₁ := interLine hnp₁
      let hnp₂ : ¬ Parallel P (parallelLineThrough P₁ (joinLine L hCB₁)) (joinLine L hOI) :=
        fun hpar ↦ not_parallel_offLine_line L C.2 hB₁
          ((parallel_parallelLineThrough P₁ (joinLine L hCB₁)).symm.trans hpar)
      have hpar₁ : parallelLineThrough X.1 (joinLine L hIB₁) = parallelThrough X.1 d₁ :=
        (eq_parallelThrough_iff (L := L)).mpr ⟨mem_parallelLineThrough X.1 _,
          directionOf_eq_iff.mpr (parallel_parallelLineThrough X.1 _)⟩
      have hpar₂ : parallelLineThrough P₁ (joinLine L hCB₁) = parallelThrough P₁ d₂ :=
        (eq_parallelThrough_iff (L := L)).mpr ⟨mem_parallelLineThrough P₁ _,
          directionOf_eq_iff.mpr (parallel_parallelLineThrough P₁ _)⟩
      have hP₁_eq : π₁ X = ⟨P₁, interLine_mem_right hnp₁⟩ :=
        ((eq_parallelProjMap_iff hd₁_OB₁).mpr (hpar₁ ▸ interLine_mem_left hnp₁)).symm
      rw [congrArg π₂ hP₁_eq]
      change (⟨interLine hnp₂, interLine_mem_right hnp₂⟩ : LinePoint L hOI) = _
      exact (eq_parallelProjMap_iff hd₂_OI).mpr (hpar₂ ▸ interLine_mem_left hnp₂)
    have hadd₁ := parallelProj_preserves_lineAdd L hd₁_OI hd₁_OB₁ hOI
      (left_mem_joinLine hOI) (right_mem_joinLine hOI) A B
    have hadd₂ := parallelProj_preserves_lineAdd L hd₂_OB₁ hd₂_OI hOB₁
      (left_mem_joinLine hOB₁) (right_mem_joinLine hOB₁)
      ⟨(π₁ A).1, mem_joinLine_of_eq L hOB₁
        (eq_joinLine_of_mem hOB₁ (left_mem_joinLine hOB₁) (right_mem_joinLine hOB₁)) (π₁ A).2⟩
      ⟨(π₁ B).1, mem_joinLine_of_eq L hOB₁
        (eq_joinLine_of_mem hOB₁ (left_mem_joinLine hOB₁) (right_mem_joinLine hOB₁)) (π₁ B).2⟩
    change lineMul L hOI (lineAdd L hOI A B) C =
      lineAdd L hOI (lineMul L hOI A C) (lineMul L hOI B C)
    rw [hmul_eq (lineAdd L hOI A B), hmul_eq A, hmul_eq B]
    ext
    have hπ₁_O : π₁ ⟨O, left_mem_joinLine hOI⟩ = ⟨O, left_mem_joinLine hOB₁⟩ :=
      ((eq_parallelProjMap_iff hd₁_OB₁).mpr (mem_parallelThrough O d₁)).symm
    have hπ₂_O : π₂ ⟨O, left_mem_joinLine hOB₁⟩ = ⟨O, left_mem_joinLine hOI⟩ :=
      ((eq_parallelProjMap_iff hd₂_OI).mpr (mem_parallelThrough O d₂)).symm
    have hO'_eq : (π₁ ⟨O, left_mem_joinLine hOI⟩).1 = O := congrArg Subtype.val hπ₁_O
    have hO''_eq : (π₂ ⟨O, left_mem_joinLine hOB₁⟩).1 = O := congrArg Subtype.val hπ₂_O
    have h1 : π₁ (lineAdd L hOI A B) =
        lineAdd L hOB₁
          ⟨(π₁ A).1, mem_joinLine_of_eq L hOB₁
            (eq_joinLine_of_mem hOB₁ (left_mem_joinLine hOB₁) (right_mem_joinLine hOB₁)) (π₁ A).2⟩
          ⟨(π₁ B).1, mem_joinLine_of_eq L hOB₁
            (eq_joinLine_of_mem hOB₁ (left_mem_joinLine hOB₁) (right_mem_joinLine hOB₁))
            (π₁ B).2⟩ := by
      ext
      have h1' := congrArg Subtype.val hadd₁
      dsimp only [lineAdd] at h1' ⊢
      rw [hO'_eq] at h1'
      exact h1'
    rw [h1]
    have h2' := congrArg Subtype.val hadd₂
    dsimp only [lineAdd] at h2' ⊢
    rw [hO''_eq] at h2'
    exact h2'
  mul_inv_cancel A hA := by
    classical
    have hOA : O ≠ A.1 := fun e ↦ hA (Subtype.ext e.symm)
    ext
    change (lineMul L hOI A (lineInv L hOI A)).1 = (unitPoint L hOI).1
    simp [lineMul, lineInv, hOA, unitPoint]
  inv_zero := by
    classical
    ext
    change (lineInv L hOI (zeroPoint L hOI)).1 = O
    simp [lineInv, zeroPoint]
  exists_pair_ne := ⟨zeroPoint L hOI, unitPoint L hOI, zeroPoint_ne_unitPoint L hOI⟩
  natCast := Nat.unaryCast
  nnratCast :=
    let _ : NatCast (LinePoint L hOI) := ⟨Nat.unaryCast⟩
    let _ : Div (LinePoint L hOI) := ⟨fun a b ↦ lineMul L hOI a (lineInv L hOI b)⟩
    NNRat.castRec
  ratCast :=
    let _ : NatCast (LinePoint L hOI) := ⟨Nat.unaryCast⟩
    let _ : IntCast (LinePoint L hOI) := ⟨Int.castDef⟩
    let _ : Div (LinePoint L hOI) := ⟨fun a b ↦ lineMul L hOI a (lineInv L hOI b)⟩
    Rat.castRec
  nnqsmul := _
  qsmul := _

end SkewFieldAlgebra

end Papers.arxiv_2209_02636

end
