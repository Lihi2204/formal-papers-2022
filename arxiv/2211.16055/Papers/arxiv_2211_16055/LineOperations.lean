module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Invariant
   and Preserving Transforms for Cross Ratio of 4-Points in a line on Desargues Affine Plane",
   arXiv:2211.16055 (v2), https://arxiv.org/abs/2211.16055. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16055.DesarguesPlane
public import Mathlib.Algebra.Field.Defs

/-!
# Geometric Operations on Lines of a Desarguesian Affine Plane

Formalization of the geometric addition and multiplication algorithms of Section 1.2 of Zaka and
Peters (`arXiv:2211.16055v2`) on a line `l_OI` in a Desarguesian affine plane `(P, L)`, under
standard Lean axioms:

- **Line Frames and Coordinates (`LineFrame`, `LineCoord`)**: A line `l : L` equipped with
  distinct origin `O ∈ l` and unit `I ∈ l`, with coordinate points `LineCoord F`.
- **Geometric Addition and Multiplication (`lineAddAux`, `lineMulAux`)**: Parallel-construction
  algorithms relative to an auxiliary point `B₁ ∉ F.line` (obtained from `exists_not_mem_line`),
  proven independent of `B₁` via Desargues' Axiom (`lineAddAux_indep`, `lineMulAux_indep`).
- **Algebraic Operations and Unit/Inverse Laws**: Instances `Add`, `Mul`, `Neg`, `Inv` on
  `LineCoord F` together with zero, one, left additive inverse, and right multiplicative inverse
  identities.
-/

@[expose] public section

namespace Papers.arxiv_2211_16055

open Configuration

section LineFrameAndCoord

/-- A coordinate frame on a line `line : L` in an affine plane `(P, L)`, specified by distinct
origin `O` and unit `I` lying on `line`. -/
structure LineFrame (P L : Type*) [Membership P L] where
  /-- Underlying line `l_OI`. -/
  line : L
  /-- Origin point `O` on `line`. -/
  origin : P
  /-- Unit point `I` on `line`. -/
  unit : P
  /-- Incidence `O ∈ line`. -/
  origin_mem : origin ∈ line
  /-- Incidence `I ∈ line`. -/
  unit_mem : unit ∈ line
  /-- Distinctness `O ≠ I`. -/
  origin_ne_unit : origin ≠ unit

/-- Points on `F.line`, wrapped as a dedicated type so algebraic operations form clean typeclass
instances on `LineCoord F`. -/
structure LineCoord {P L : Type*} [Membership P L] (F : LineFrame P L) where
  /-- Ambient point in `P`. -/
  point : P
  /-- Incidence `point ∈ F.line`. -/
  mem_line : point ∈ F.line

namespace LineCoord

variable {P L : Type*} [Membership P L] {F : LineFrame P L}

/-- Extensionality for `LineCoord F`. -/
@[ext] theorem ext {x y : LineCoord F} (h : x.point = y.point) : x = y := by
  cases x; cases y; congr

/-- Zero element `0 = O` on `LineCoord F`. -/
instance instZero : Zero (LineCoord F) := ⟨⟨F.origin, F.origin_mem⟩⟩

/-- Unit element `1 = I` on `LineCoord F`. -/
instance instOne : One (LineCoord F) := ⟨⟨F.unit, F.unit_mem⟩⟩

@[simp] lemma zero_point : (0 : LineCoord F).point = F.origin := rfl
@[simp] lemma one_point : (1 : LineCoord F).point = F.unit := rfl

/-- `LineCoord F` is nontrivial since `F.origin ≠ F.unit`. -/
instance instNontrivial : Nontrivial (LineCoord F) :=
  ⟨⟨0, 1, fun h ↦ F.origin_ne_unit (congrArg LineCoord.point h)⟩⟩

end LineCoord

end LineFrameAndCoord

section GeometricOperations

variable {P L : Type*} [Membership P L] [AffinePlane P L]

/-- An auxiliary point `B₁ ∉ l` exists off any line `l` in an affine plane. -/
lemma exists_not_mem_line (l : L) : ∃ B₁ : P, B₁ ∉ l :=
  Nondegenerate.exists_point (P := P) l

omit [AffinePlane P L] in
/-- Distinctness of `p ∈ l` from any point `B₁ ∉ l`. -/
lemma ne_of_mem_of_not_mem {p B₁ : P} {l : L} (hp : p ∈ l) (hB₁ : B₁ ∉ l) : p ≠ B₁ :=
  fun h ↦ hB₁ (h ▸ hp)

/-- The joining line `p B₁` for `p ∈ l` and `B₁ ∉ l` has direction distinct from `l`. -/
lemma directionOf_lineThrough_ne_of_not_mem {p B₁ : P} {l : L}
    (hp : p ∈ l) (hB₁ : B₁ ∉ l) :
    directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem hp hB₁)) ≠ directionOf P l := by
  intro hdir
  have hpar : Parallel P (lineThrough (L := L) (ne_of_mem_of_not_mem hp hB₁)) l :=
    directionOf_eq_iff.mp hdir
  exact hB₁ (hpar.eq_of_mem (mem_lineThrough_left _) hp ▸ mem_lineThrough_right _)

/-- For `p ≠ q` on `l` and `B₁ ∉ l`, the joining lines `p B₁` and `q B₁` have distinct
directions. -/
lemma directionOf_lineThrough_ne_lineThrough {p q B₁ : P} {l : L}
    (hpq : p ≠ q) (hp : p ∈ l) (hq : q ∈ l) (hB₁ : B₁ ∉ l) :
    directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem hp hB₁)) ≠
      directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem hq hB₁)) := by
  intro hdir
  have hpar : Parallel P (lineThrough (L := L) (ne_of_mem_of_not_mem hp hB₁))
      (lineThrough (L := L) (ne_of_mem_of_not_mem hq hB₁)) :=
    directionOf_eq_iff.mp hdir
  have heq : lineThrough (L := L) (ne_of_mem_of_not_mem hp hB₁) =
      lineThrough (L := L) (ne_of_mem_of_not_mem hq hB₁) :=
    hpar.eq_of_mem (mem_lineThrough_right _) (mem_lineThrough_right _)
  have hql : q ∈ lineThrough (L := L) (ne_of_mem_of_not_mem hp hB₁) :=
    heq ▸ mem_lineThrough_left _
  have hl : lineThrough (L := L) (ne_of_mem_of_not_mem hp hB₁) = l :=
    (lineThrough_eq_of_mem hpq (mem_lineThrough_left _) hql).symm.trans
      (lineThrough_eq_of_mem hpq hp hq)
  exact hB₁ (hl ▸ mem_lineThrough_right _)

/-- Step 1 point `P₁` in the geometric addition algorithm on `F` with auxiliary point `B₁ ∉ F.line`:
the intersection of the line through `B₁` parallel to `F.line` and the line through `A` parallel
to `O B₁`. -/
noncomputable def lineAddStep1 {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) : P :=
  AffinePlane.interPoint
    (not_parallel_parallelThrough_parallelThrough
      (directionOf_lineThrough_ne_of_not_mem F.origin_mem hB₁).symm B₁ A.point)

lemma lineAddStep1_mem_parallel_line {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) :
    lineAddStep1 hB₁ A ∈ parallelThrough B₁ (directionOf P F.line) :=
  AffinePlane.interPoint_mem_left _

lemma lineAddStep1_mem_parallel_OB₁ {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) :
    lineAddStep1 hB₁ A ∈ parallelThrough A.point
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁))) :=
  AffinePlane.interPoint_mem_right _

lemma lineAddStep1_not_mem_line {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) :
    lineAddStep1 hB₁ A ∉ F.line := by
  intro hmem
  have hpar : Parallel P (parallelThrough B₁ (directionOf P F.line)) F.line :=
    directionOf_eq_iff.mp (directionOf_parallelThrough B₁ (directionOf P F.line))
  exact hB₁ (hpar.eq_of_mem (lineAddStep1_mem_parallel_line hB₁ A) hmem ▸ mem_parallelThrough _ _)

lemma lineAddNotParallel {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A B : LineCoord F) :
    ¬ Parallel P (parallelThrough (lineAddStep1 hB₁ A)
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁)))) F.line :=
  not_parallel_parallelThrough
    (directionOf_lineThrough_ne_of_not_mem B.mem_line hB₁) (lineAddStep1 hB₁ A)

/-- Geometric addition on `LineCoord F` relative to an auxiliary point `B₁ ∉ F.line`
(Section 1.2, Addition Algorithm, Fig. 2(a)). -/
noncomputable def lineAddAux {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A B : LineCoord F) : LineCoord F where
  point := AffinePlane.interPoint (lineAddNotParallel hB₁ A B)
  mem_line := AffinePlane.interPoint_mem_right (lineAddNotParallel hB₁ A B)

lemma lineAddAux_mem_parallel {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A B : LineCoord F) :
    (lineAddAux hB₁ A B).point ∈ parallelThrough (lineAddStep1 hB₁ A)
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁))) :=
  AffinePlane.interPoint_mem_left (lineAddNotParallel hB₁ A B)

lemma eq_lineAddAux_iff {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A B C : LineCoord F} :
    C = lineAddAux hB₁ A B ↔
      C.point ∈ parallelThrough (lineAddStep1 hB₁ A)
        (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁))) := by
  refine ⟨by rintro rfl; exact lineAddAux_mem_parallel hB₁ A B, fun hC ↦ ?_⟩
  ext
  exact (AffinePlane.eq_interPoint_iff (lineAddNotParallel hB₁ A B)).mpr ⟨hC, C.mem_line⟩

@[simp] lemma lineAddAux_zero_left {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (B : LineCoord F) : lineAddAux hB₁ 0 B = B := by
  have hP₁ : lineAddStep1 hB₁ 0 = B₁ := by
    refine ((AffinePlane.eq_interPoint_iff _).mpr ⟨mem_parallelThrough _ _, ?_⟩).symm
    dsimp only [LineCoord.zero_point]
    have hl : parallelThrough F.origin
        (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁))) =
        lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁) :=
      (eq_parallelThrough_iff.mpr ⟨mem_lineThrough_left _, rfl⟩).symm
    rw [hl]; exact mem_lineThrough_right _
  refine ((eq_lineAddAux_iff hB₁).mpr ?_).symm
  rw [hP₁]
  have hl : parallelThrough B₁
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁))) =
      lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁) :=
    (eq_parallelThrough_iff.mpr ⟨mem_lineThrough_right _, rfl⟩).symm
  rw [hl]; exact mem_lineThrough_left _

@[simp] lemma lineAddAux_zero_right {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) : lineAddAux hB₁ A 0 = A := by
  refine ((eq_lineAddAux_iff hB₁).mpr ?_).symm
  have hl : parallelThrough (lineAddStep1 hB₁ A)
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem (0 : LineCoord F).mem_line hB₁))) =
      parallelThrough A.point
        (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁))) :=
    (eq_parallelThrough_iff.mpr ⟨lineAddStep1_mem_parallel_OB₁ hB₁ A,
      directionOf_parallelThrough _ _⟩).symm
  rw [hl]; exact mem_parallelThrough _ _

/-- Step 1 point `P₁` in the geometric multiplication algorithm on `F` with auxiliary point
`B₁ ∉ F.line`: the intersection of `parallelThrough A [I B₁]` with `O B₁`. -/
noncomputable def lineMulStep1 {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) : P :=
  AffinePlane.interPoint
    (not_parallel_parallelThrough
      (directionOf_lineThrough_ne_lineThrough F.origin_ne_unit.symm F.unit_mem F.origin_mem hB₁)
      A.point)

lemma lineMulStep1_mem_parallel_IB₁ {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) :
    lineMulStep1 hB₁ A ∈ parallelThrough A.point
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.unit_mem hB₁))) :=
  AffinePlane.interPoint_mem_left _

lemma lineMulStep1_mem_OB₁ {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) :
    lineMulStep1 hB₁ A ∈
      lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁) :=
  AffinePlane.interPoint_mem_right _

lemma lineMulNotParallel {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A B : LineCoord F) :
    ¬ Parallel P (parallelThrough (lineMulStep1 hB₁ A)
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁)))) F.line :=
  not_parallel_parallelThrough
    (directionOf_lineThrough_ne_of_not_mem B.mem_line hB₁) (lineMulStep1 hB₁ A)

/-- Geometric multiplication on `LineCoord F` relative to an auxiliary point `B₁ ∉ F.line`
(Section 1.2, Multiplication Algorithm, Fig. 2(b)). -/
noncomputable def lineMulAux {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A B : LineCoord F) : LineCoord F where
  point := AffinePlane.interPoint (lineMulNotParallel hB₁ A B)
  mem_line := AffinePlane.interPoint_mem_right (lineMulNotParallel hB₁ A B)

lemma lineMulAux_mem_parallel {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A B : LineCoord F) :
    (lineMulAux hB₁ A B).point ∈ parallelThrough (lineMulStep1 hB₁ A)
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁))) :=
  AffinePlane.interPoint_mem_left (lineMulNotParallel hB₁ A B)

lemma eq_lineMulAux_iff {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A B C : LineCoord F} :
    C = lineMulAux hB₁ A B ↔
      C.point ∈ parallelThrough (lineMulStep1 hB₁ A)
        (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁))) := by
  refine ⟨by rintro rfl; exact lineMulAux_mem_parallel hB₁ A B, fun hC ↦ ?_⟩
  ext
  exact (AffinePlane.eq_interPoint_iff (lineMulNotParallel hB₁ A B)).mpr ⟨hC, C.mem_line⟩

@[simp] lemma lineMulStep1_zero {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line) :
    lineMulStep1 hB₁ 0 = F.origin :=
  ((AffinePlane.eq_interPoint_iff _).mpr
    ⟨mem_parallelThrough _ _, mem_lineThrough_left _⟩).symm

@[simp] lemma lineMulStep1_one {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line) :
    lineMulStep1 hB₁ 1 = B₁ := by
  refine ((AffinePlane.eq_interPoint_iff _).mpr ⟨?_, mem_lineThrough_right _⟩).symm
  dsimp only [LineCoord.one_point]
  have hl : parallelThrough F.unit
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.unit_mem hB₁))) =
      lineThrough (L := L) (ne_of_mem_of_not_mem F.unit_mem hB₁) :=
    (eq_parallelThrough_iff.mpr ⟨mem_lineThrough_left _, rfl⟩).symm
  rw [hl]; exact mem_lineThrough_right _

@[simp] lemma lineMulAux_zero_left {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (B : LineCoord F) : lineMulAux hB₁ 0 B = 0 := by
  refine ((eq_lineMulAux_iff hB₁).mpr ?_).symm
  rw [lineMulStep1_zero]
  exact mem_parallelThrough _ _

@[simp] lemma lineMulAux_zero_right {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) : lineMulAux hB₁ A 0 = 0 := by
  refine ((eq_lineMulAux_iff hB₁).mpr ?_).symm
  have hl : parallelThrough (lineMulStep1 hB₁ A)
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem (0 : LineCoord F).mem_line hB₁))) =
      lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁) :=
    (eq_parallelThrough_iff.mpr ⟨lineMulStep1_mem_OB₁ hB₁ A, rfl⟩).symm
  rw [hl]; exact mem_lineThrough_left _

@[simp] lemma lineMulAux_one_left {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (B : LineCoord F) : lineMulAux hB₁ 1 B = B := by
  refine ((eq_lineMulAux_iff hB₁).mpr ?_).symm
  rw [lineMulStep1_one]
  have hl : parallelThrough B₁
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁))) =
      lineThrough (L := L) (ne_of_mem_of_not_mem B.mem_line hB₁) :=
    (eq_parallelThrough_iff.mpr ⟨mem_lineThrough_right _, rfl⟩).symm
  rw [hl]; exact mem_lineThrough_left _

@[simp] lemma lineMulAux_one_right {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) : lineMulAux hB₁ A 1 = A := by
  refine ((eq_lineMulAux_iff hB₁).mpr ?_).symm
  have hl : parallelThrough (lineMulStep1 hB₁ A)
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem (1 : LineCoord F).mem_line hB₁))) =
      parallelThrough A.point
        (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.unit_mem hB₁))) :=
    (eq_parallelThrough_iff.mpr ⟨lineMulStep1_mem_parallel_IB₁ hB₁ A,
      directionOf_parallelThrough _ _⟩).symm
  rw [hl]; exact mem_parallelThrough _ _

end GeometricOperations

section DesarguesHelpers

variable {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L]

omit [IsDesarguesian P L] in
private lemma side_ne_of_joining_ne {A B A' B' : P} {lAA' lBB' lAB lA'B' : L}
    (h12 : lAA' ≠ lBB') (hA1 : A ∈ lAA') (hA'1 : A' ∈ lAA')
    (hB2 : B ∈ lBB') (hB'2 : B' ∈ lBB') (hAA' : A ≠ A') (hBB' : B ≠ B')
    (hA_AB : A ∈ lAB) (hB_AB : B ∈ lAB)
    (hA'_A'B' : A' ∈ lA'B') (hB'_A'B' : B' ∈ lA'B') : lAB ≠ lA'B' := by
  intro heq
  have hl1 : lAA' = lAB := PartialLinear.eq_of_ne_point hAA' hA1 hA'1 hA_AB (heq ▸ hA'_A'B')
  have hl2 : lBB' = lAB := PartialLinear.eq_of_ne_point hBB' hB2 hB'2 hB_AB (heq ▸ hB'_A'B')
  exact h12 (hl1.trans hl2.symm)

/-- Parallel-perspective Desargues helper returning
`Parallel P (lineThrough hAC) (lineThrough hA'C')`. -/
lemma desargues_parallel_side {A B C A' B' C' : P}
    {lAA' lBB' lCC' : L}
    (h12 : lAA' ≠ lBB') (h23 : lBB' ≠ lCC') (h13 : lAA' ≠ lCC')
    (hA1 : A ∈ lAA') (hA'1 : A' ∈ lAA')
    (hB2 : B ∈ lBB') (hB'2 : B' ∈ lBB')
    (hC3 : C ∈ lCC') (hC'3 : C' ∈ lCC')
    (hAA' : A ≠ A') (hBB' : B ≠ B') (hCC' : C ≠ C')
    (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C)
    (hA'B' : A' ≠ B') (hB'C' : B' ≠ C') (hA'C' : A' ≠ C')
    (hpar12 : Parallel P lAA' lBB') (hpar23 : Parallel P lBB' lCC')
    (hparAB : Parallel P (lineThrough (L := L) hAB) (lineThrough (L := L) hA'B'))
    (hparBC : Parallel P (lineThrough (L := L) hBC) (lineThrough (L := L) hB'C')) :
    Parallel P (lineThrough (L := L) hAC) (lineThrough (L := L) hA'C') :=
  IsDesarguesian.desargues
    ⟨h12, h23, h13, hA1, hA'1, hB2, hB'2, hC3, hC'3,
     hAB, hBC, hAC, hA'B', hB'C', hA'C',
     mem_lineThrough_left (L := L) hAB, mem_lineThrough_right (L := L) hAB,
     mem_lineThrough_left (L := L) hA'B', mem_lineThrough_right (L := L) hA'B',
     mem_lineThrough_left (L := L) hBC, mem_lineThrough_right (L := L) hBC,
     mem_lineThrough_left (L := L) hB'C', mem_lineThrough_right (L := L) hB'C',
     mem_lineThrough_left (L := L) hAC, mem_lineThrough_right (L := L) hAC,
     mem_lineThrough_left (L := L) hA'C', mem_lineThrough_right (L := L) hA'C',
     side_ne_of_joining_ne h12 hA1 hA'1 hB2 hB'2 hAA' hBB'
       (mem_lineThrough_left (L := L) hAB) (mem_lineThrough_right (L := L) hAB)
       (mem_lineThrough_left (L := L) hA'B') (mem_lineThrough_right (L := L) hA'B'),
     side_ne_of_joining_ne h23 hB2 hB'2 hC3 hC'3 hBB' hCC'
       (mem_lineThrough_left (L := L) hBC) (mem_lineThrough_right (L := L) hBC)
       (mem_lineThrough_left (L := L) hB'C') (mem_lineThrough_right (L := L) hB'C'),
     Or.inl ⟨hpar12, hpar23⟩, hparAB, hparBC⟩

/-- Central-perspective Desargues helper returning
`Parallel P (lineThrough hAC) (lineThrough hA'C')`. -/
lemma desargues_central_side {A B C A' B' C' O₀ : P}
    {lAA' lBB' lCC' : L}
    (h12 : lAA' ≠ lBB') (h23 : lBB' ≠ lCC') (h13 : lAA' ≠ lCC')
    (hA1 : A ∈ lAA') (hA'1 : A' ∈ lAA')
    (hB2 : B ∈ lBB') (hB'2 : B' ∈ lBB')
    (hC3 : C ∈ lCC') (hC'3 : C' ∈ lCC')
    (hAA' : A ≠ A') (hBB' : B ≠ B') (hCC' : C ≠ C')
    (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C)
    (hA'B' : A' ≠ B') (hB'C' : B' ≠ C') (hA'C' : A' ≠ C')
    (hO1 : O₀ ∈ lAA') (hO2 : O₀ ∈ lBB') (hO3 : O₀ ∈ lCC')
    (hparAB : Parallel P (lineThrough (L := L) hAB) (lineThrough (L := L) hA'B'))
    (hparBC : Parallel P (lineThrough (L := L) hBC) (lineThrough (L := L) hB'C')) :
    Parallel P (lineThrough (L := L) hAC) (lineThrough (L := L) hA'C') :=
  IsDesarguesian.desargues
    ⟨h12, h23, h13, hA1, hA'1, hB2, hB'2, hC3, hC'3,
     hAB, hBC, hAC, hA'B', hB'C', hA'C',
     mem_lineThrough_left (L := L) hAB, mem_lineThrough_right (L := L) hAB,
     mem_lineThrough_left (L := L) hA'B', mem_lineThrough_right (L := L) hA'B',
     mem_lineThrough_left (L := L) hBC, mem_lineThrough_right (L := L) hBC,
     mem_lineThrough_left (L := L) hB'C', mem_lineThrough_right (L := L) hB'C',
     mem_lineThrough_left (L := L) hAC, mem_lineThrough_right (L := L) hAC,
     mem_lineThrough_left (L := L) hA'C', mem_lineThrough_right (L := L) hA'C',
     side_ne_of_joining_ne h12 hA1 hA'1 hB2 hB'2 hAA' hBB'
       (mem_lineThrough_left (L := L) hAB) (mem_lineThrough_right (L := L) hAB)
       (mem_lineThrough_left (L := L) hA'B') (mem_lineThrough_right (L := L) hA'B'),
     side_ne_of_joining_ne h23 hB2 hB'2 hC3 hC'3 hBB' hCC'
       (mem_lineThrough_left (L := L) hBC) (mem_lineThrough_right (L := L) hBC)
       (mem_lineThrough_left (L := L) hB'C') (mem_lineThrough_right (L := L) hB'C'),
     Or.inr ⟨O₀, hO1, hO2, hO3⟩, hparAB, hparBC⟩

end DesarguesHelpers

section OperationIndependence

variable {P L : Type*} [Membership P L] [AffinePlane P L]

lemma parallel_parallelThrough_self (p : P) (l : L) :
    Parallel P (parallelThrough p (directionOf P l)) l :=
  directionOf_eq_iff.mp (directionOf_parallelThrough p (directionOf P l))

lemma lineThrough_parallel_of_mem {p q : P} {l : L} (hpq : p ≠ q)
    (hp : p ∈ l) (hq : q ∈ l) : Parallel P (lineThrough (L := L) hpq) l :=
  (lineThrough_eq_of_mem hpq hp hq) ▸ Parallel.refl l

lemma lineThrough_parallel_parallelThrough {p q r : P} {l : L} (hpq : p ≠ q)
    (hp : p ∈ parallelThrough r (directionOf P l))
    (hq : q ∈ parallelThrough r (directionOf P l)) :
    Parallel P (lineThrough (L := L) hpq) l :=
  (lineThrough_parallel_of_mem hpq hp hq).trans (parallel_parallelThrough_self r l)

lemma lineMulStep1_ne_unit_of_ne_zero {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A : LineCoord F} (_hA : A ≠ 0) : lineMulStep1 hB₁ A ≠ F.unit := by
  intro heq
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hI_mem : F.unit ∈ lineThrough (L := L) hOB₁ := by
    rw [← heq]; exact lineMulStep1_mem_OB₁ hB₁ A
  have hl : lineThrough (L := L) hOB₁ = F.line :=
    (lineThrough_eq_of_mem F.origin_ne_unit (mem_lineThrough_left (L := L) hOB₁) hI_mem).symm.trans
      (lineThrough_eq_of_mem F.origin_ne_unit F.origin_mem F.unit_mem)
  exact hB₁ (hl ▸ mem_lineThrough_right (L := L) hOB₁)

lemma lineMulStep1_ne_origin_of_ne_zero {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A : LineCoord F} (hA : A ≠ 0) : lineMulStep1 hB₁ A ≠ F.origin := by
  intro heq
  have hAO : A.point ≠ F.origin := fun h ↦ hA (LineCoord.ext h)
  have hIB₁ := ne_of_mem_of_not_mem F.unit_mem hB₁
  have hm := lineMulStep1_mem_parallel_IB₁ hB₁ A
  rw [heq] at hm
  have hpar := lineThrough_parallel_parallelThrough hAO.symm hm (mem_parallelThrough A.point _)
  have heq_l := (hpar.symm.trans (lineThrough_parallel_of_mem hAO.symm
    F.origin_mem A.mem_line)).eq_of_mem (mem_lineThrough_left (L := L) hIB₁) F.unit_mem
  exact hB₁ (heq_l ▸ mem_lineThrough_right (L := L) hIB₁)

lemma lineMulStep1_ne_aux_of_ne_one {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A : LineCoord F} (hA : A ≠ 1) : lineMulStep1 hB₁ A ≠ B₁ := by
  intro hBeq
  have hAI : A.point ≠ F.unit := fun h ↦ hA (LineCoord.ext h)
  have hIB₁ := ne_of_mem_of_not_mem F.unit_mem hB₁
  have hpar := parallel_parallelThrough_self A.point (lineThrough (L := L) hIB₁)
  have hm := lineMulStep1_mem_parallel_IB₁ hB₁ A
  rw [hBeq] at hm
  have heq := hpar.eq_of_mem hm (mem_lineThrough_right (L := L) hIB₁)
  have hA_mem : A.point ∈ lineThrough (L := L) hIB₁ := by
    rw [← heq]; exact mem_parallelThrough _ _
  have hl : lineThrough (L := L) hIB₁ = F.line :=
    (lineThrough_eq_of_mem hAI hA_mem (mem_lineThrough_left (L := L) hIB₁)).symm.trans
      (lineThrough_eq_of_mem hAI A.mem_line F.unit_mem)
  exact hB₁ (hl ▸ mem_lineThrough_right (L := L) hIB₁)

lemma lineMulStep1_not_mem_line {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A : LineCoord F} (hA : A ≠ 0) : lineMulStep1 hB₁ A ∉ F.line := by
  intro hmem
  have hP₁_ne_O := lineMulStep1_ne_origin_of_ne_zero hB₁ hA
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hl : lineThrough (L := L) hOB₁ = F.line :=
    (lineThrough_eq_of_mem hP₁_ne_O.symm (mem_lineThrough_left (L := L) hOB₁)
      (lineMulStep1_mem_OB₁ hB₁ A)).symm.trans
      (lineThrough_eq_of_mem hP₁_ne_O.symm F.origin_mem hmem)
  exact hB₁ (hl ▸ mem_lineThrough_right (L := L) hOB₁)

lemma lineMulAux_ne_zero {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A B : LineCoord F} (hA : A ≠ 0) (hB : B ≠ 0) : lineMulAux hB₁ A B ≠ 0 := by
  intro h0
  have hBO : B.point ≠ F.origin := fun h ↦ hB (LineCoord.ext h)
  have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hP₁O := (lineMulStep1_ne_origin_of_ne_zero hB₁ hA).symm
  have hm := lineMulAux_mem_parallel hB₁ A B
  rw [congrArg LineCoord.point h0] at hm
  have hpar := lineThrough_parallel_parallelThrough hP₁O hm
    (mem_parallelThrough (lineMulStep1 hB₁ A) _)
  have hl_P₁O : lineThrough (L := L) hP₁O = lineThrough (L := L) hOB₁ :=
    lineThrough_eq_of_mem hP₁O (mem_lineThrough_left (L := L) hOB₁) (lineMulStep1_mem_OB₁ hB₁ A)
  have heq : lineThrough (L := L) hOB₁ = lineThrough (L := L) hBB₁ :=
    (hl_P₁O ▸ hpar).eq_of_mem
      (mem_lineThrough_right (L := L) hOB₁) (mem_lineThrough_right (L := L) hBB₁)
  have hB_mem : B.point ∈ lineThrough (L := L) hOB₁ := by
    rw [heq]; exact mem_lineThrough_left (L := L) hBB₁
  have hl : lineThrough (L := L) hOB₁ = F.line :=
    (lineThrough_eq_of_mem hBO hB_mem (mem_lineThrough_left (L := L) hOB₁)).symm.trans
      (lineThrough_eq_of_mem hBO B.mem_line F.origin_mem)
  exact hB₁ (hl ▸ mem_lineThrough_right (L := L) hOB₁)

lemma lineMulAux_ne_right {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A B : LineCoord F} (hA1 : A ≠ 1) (hB0 : B ≠ 0) : lineMulAux hB₁ A B ≠ B := by
  intro hBeq
  have hBO : B.point ≠ F.origin := fun h ↦ hB0 (LineCoord.ext h)
  have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hP₁_ne_B₁ := lineMulStep1_ne_aux_of_ne_one hB₁ hA1
  have hm := lineMulAux_mem_parallel hB₁ A B
  rw [congrArg LineCoord.point hBeq] at hm
  have heq := (parallel_parallelThrough_self (lineMulStep1 hB₁ A)
    (lineThrough (L := L) hBB₁)).eq_of_mem hm (mem_lineThrough_left (L := L) hBB₁)
  have hP₁_mem : lineMulStep1 hB₁ A ∈ lineThrough (L := L) hBB₁ := by
    rw [← heq]; exact mem_parallelThrough _ _
  have hl1 : lineThrough (L := L) hOB₁ = lineThrough (L := L) hBB₁ :=
    (lineThrough_eq_of_mem hP₁_ne_B₁ (lineMulStep1_mem_OB₁ hB₁ A)
      (mem_lineThrough_right (L := L) hOB₁)).symm.trans
      (lineThrough_eq_of_mem hP₁_ne_B₁ hP₁_mem (mem_lineThrough_right (L := L) hBB₁))
  have hB_mem : B.point ∈ lineThrough (L := L) hOB₁ := by
    rw [hl1]; exact mem_lineThrough_left (L := L) hBB₁
  have hl2 : lineThrough (L := L) hOB₁ = F.line :=
    (lineThrough_eq_of_mem hBO hB_mem (mem_lineThrough_left (L := L) hOB₁)).symm.trans
      (lineThrough_eq_of_mem hBO B.mem_line F.origin_mem)
  exact hB₁ (hl2 ▸ mem_lineThrough_right (L := L) hOB₁)

lemma lineAddStep1_ne_aux {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A : LineCoord F} (hA : A ≠ 0) : lineAddStep1 hB₁ A ≠ B₁ := by
  intro hBeq
  have hAO : A.point ≠ F.origin := fun h ↦ hA (LineCoord.ext h)
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hpar := parallel_parallelThrough_self A.point (lineThrough (L := L) hOB₁)
  have hm := lineAddStep1_mem_parallel_OB₁ hB₁ A
  rw [hBeq] at hm
  have heq := hpar.eq_of_mem hm (mem_lineThrough_right (L := L) hOB₁)
  have hA_mem : A.point ∈ lineThrough (L := L) hOB₁ := by
    rw [← heq]; exact mem_parallelThrough _ _
  have hl : lineThrough (L := L) hOB₁ = F.line :=
    (lineThrough_eq_of_mem hAO hA_mem (mem_lineThrough_left (L := L) hOB₁)).symm.trans
      (lineThrough_eq_of_mem hAO A.mem_line F.origin_mem)
  exact hB₁ (hl ▸ mem_lineThrough_right (L := L) hOB₁)

lemma lineAddAux_ne_right {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A B : LineCoord F} (hA : A ≠ 0) : lineAddAux hB₁ A B ≠ B := by
  intro hBeq
  have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
  have hm := lineAddAux_mem_parallel hB₁ A B
  rw [congrArg LineCoord.point hBeq] at hm
  have heq := (parallel_parallelThrough_self (lineAddStep1 hB₁ A)
    (lineThrough (L := L) hBB₁)).eq_of_mem hm (mem_lineThrough_left (L := L) hBB₁)
  have hP_mem : lineAddStep1 hB₁ A ∈ lineThrough (L := L) hBB₁ := by
    rw [← heq]; exact mem_parallelThrough _ _
  have hl : lineThrough (L := L) hBB₁ = parallelThrough B₁ (directionOf P F.line) :=
    PartialLinear.eq_of_ne_point (lineAddStep1_ne_aux hB₁ hA)
      hP_mem (mem_lineThrough_right (L := L) hBB₁)
      (lineAddStep1_mem_parallel_line hB₁ A) (mem_parallelThrough _ _)
  have hFm₁ : F.line ≠ parallelThrough B₁ (directionOf P F.line) :=
    fun heq' ↦ hB₁ (heq' ▸ mem_parallelThrough _ _)
  exact hFm₁ ((parallel_parallelThrough_self B₁ F.line).symm.eq_of_mem
    B.mem_line (hl ▸ mem_lineThrough_left (L := L) hBB₁))

private lemma exists_aux_not_mem_parallel (F : LineFrame P L) (B₁ : P) (hB₁ : B₁ ∉ F.line)
    (C : LineCoord F) (hC0 : C ≠ 0) (hC1 : C ≠ 1) :
    ∃ B₂ : P, B₂ ∉ F.line ∧ B₂ ∉ parallelThrough B₁ (directionOf P F.line) := by
  refine ⟨lineMulStep1 hB₁ C, lineMulStep1_not_mem_line hB₁ hC0, fun hmem ↦ ?_⟩
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hne := (lineMulStep1_ne_aux_of_ne_one hB₁ hC1).symm
  have hl : lineThrough (L := L) hOB₁ = parallelThrough B₁ (directionOf P F.line) :=
    (lineThrough_eq_of_mem hne (mem_lineThrough_right (L := L) hOB₁)
      (lineMulStep1_mem_OB₁ hB₁ C)).symm.trans
      (lineThrough_eq_of_mem hne (mem_parallelThrough _ _) hmem)
  exact hB₁ ((parallel_parallelThrough_self B₁ F.line).eq_of_mem
    (hl ▸ mem_lineThrough_left (L := L) hOB₁) F.origin_mem ▸ mem_parallelThrough _ _)

private lemma exists_aux_ray_ne (F : LineFrame P L) (B₁ : P) (hB₁ : B₁ ∉ F.line) :
    ∃ (B₂ : P) (hB₂ : B₂ ∉ F.line),
      lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁) ≠
        lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₂) := by
  let lOB₁ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁)
  obtain ⟨d₁, d₂, d₃, hd12, hd13, hd23⟩ :=
    AffinePlane.exists_three_directions (P := P) (L := L)
  have exists_dir :
      ∃ d : Direction P L, d ≠ directionOf P F.line ∧ d ≠ directionOf P lOB₁ := by
    by_cases h1F : d₁ = directionOf P F.line
    · subst h1F
      by_cases h2L : d₂ = directionOf P lOB₁
      · exact ⟨d₃, hd13.symm, h2L ▸ hd23.symm⟩
      · exact ⟨d₂, hd12.symm, h2L⟩
    · by_cases h1L : d₁ = directionOf P lOB₁
      · subst h1L
        by_cases h2F : d₂ = directionOf P F.line
        · exact ⟨d₃, h2F ▸ hd23.symm, hd13.symm⟩
        · exact ⟨d₂, h2F, hd12.symm⟩
      · exact ⟨d₁, h1F, h1L⟩
  obtain ⟨d₃', hd₃F, hd₃L⟩ := exists_dir
  obtain ⟨B₃, B₃', hB₃_ne, hB₃_m, hB₃'_m⟩ :=
    AffinePlane.exists_pair_mem_line (P := P) (parallelThrough F.origin d₃')
  have hB₃_choice : ∃ X : P, X ∈ parallelThrough F.origin d₃' ∧ X ≠ F.origin := by
    rcases eq_or_ne B₃ F.origin with rfl | hne
    · exact ⟨B₃', hB₃'_m, hB₃_ne.symm⟩
    · exact ⟨B₃, hB₃_m, hne⟩
  obtain ⟨X₃, hX₃_m, hX₃_neO⟩ := hB₃_choice
  have hX₃_notF : X₃ ∉ F.line := by
    intro hmem
    have hl : parallelThrough F.origin d₃' = F.line :=
      (lineThrough_eq_of_mem hX₃_neO.symm (mem_parallelThrough _ _) hX₃_m).symm.trans
        (lineThrough_eq_of_mem hX₃_neO.symm F.origin_mem hmem)
    exact hd₃F ((directionOf_parallelThrough F.origin d₃').symm.trans (congrArg _ hl))
  refine ⟨X₃, hX₃_notF, ?_⟩
  intro heq
  have hl_eq : lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hX₃_notF) =
      parallelThrough F.origin d₃' :=
    lineThrough_eq_of_mem (ne_of_mem_of_not_mem F.origin_mem hX₃_notF)
      (mem_parallelThrough _ _) hX₃_m
  exact hd₃L ((directionOf_parallelThrough F.origin d₃').symm.trans
    (congrArg _ (hl_eq.symm.trans heq.symm)))

variable [IsDesarguesian P L]

private lemma lineMulAux_indep_of_line_ne {F : LineFrame P L} {B₁ B₂ : P}
    (hB₁ : B₁ ∉ F.line) (hB₂ : B₂ ∉ F.line)
    (hl_ne : lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁) ≠
      lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₂))
    (A B : LineCoord F) :
    lineMulAux hB₁ A B = lineMulAux hB₂ A B := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp
  rcases eq_or_ne A 1 with rfl | hA1
  · simp
  rcases eq_or_ne B 0 with rfl | hB0
  · simp
  rcases eq_or_ne B 1 with rfl | hB1_unit
  · simp
  have hB₁B₂ : B₁ ≠ B₂ := fun h ↦ hl_ne (by subst h; rfl)
  have hAI : A.point ≠ F.unit := fun h ↦ hA1 (LineCoord.ext h)
  have hP₁_ne_O := lineMulStep1_ne_origin_of_ne_zero hB₁ hA0
  have hP₁_ne_B₁ := lineMulStep1_ne_aux_of_ne_one hB₁ hA1
  have hP₁_not_F := lineMulStep1_not_mem_line hB₁ hA0
  have hP₂_ne_O := lineMulStep1_ne_origin_of_ne_zero hB₂ hA0
  have hP₂_ne_B₂ := lineMulStep1_ne_aux_of_ne_one hB₂ hA1
  have hP₂_not_F := lineMulStep1_not_mem_line hB₂ hA0
  let P₁ := lineMulStep1 hB₁ A
  let P₂ := lineMulStep1 hB₂ A
  let C₁ := lineMulAux hB₁ A B
  have hP₁P₂ : P₁ ≠ P₂ := by
    intro heq
    have hP₂_mem : P₂ ∈ lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₂) :=
      lineMulStep1_mem_OB₁ hB₂ A
    rw [← heq] at hP₂_mem
    exact hP₁_ne_O (PartialLinear.eq_of_ne_line hl_ne
      (lineMulStep1_mem_OB₁ hB₁ A) (mem_lineThrough_left (L := L) _)
      hP₂_mem (mem_lineThrough_left (L := L) _))
  have hl1F : lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁) ≠ F.line :=
    lineThrough_ne_of_not_mem _ hB₁
  have hl2F : lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₂) ≠ F.line :=
    lineThrough_ne_of_not_mem _ hB₂
  have hIB₁ := ne_of_mem_of_not_mem F.unit_mem hB₁
  have hIB₂ := ne_of_mem_of_not_mem F.unit_mem hB₂
  have hAP₁ := ne_of_mem_of_not_mem A.mem_line hP₁_not_F
  have hAP₂ := ne_of_mem_of_not_mem A.mem_line hP₂_not_F
  have hpar_B₁B₂_P₁P₂ :
      Parallel P (lineThrough (L := L) hB₁B₂) (lineThrough (L := L) hP₁P₂) :=
    desargues_central_side hl1F hl2F.symm hl_ne
      (mem_lineThrough_right (L := L) _) (lineMulStep1_mem_OB₁ hB₁ A)
      F.unit_mem A.mem_line
      (mem_lineThrough_right (L := L) _) (lineMulStep1_mem_OB₁ hB₂ A)
      hP₁_ne_B₁.symm hAI.symm hP₂_ne_B₂.symm
      hIB₁.symm hIB₂ hB₁B₂
      hAP₁.symm hAP₂ hP₁P₂
      (mem_lineThrough_left (L := L) _) F.origin_mem (mem_lineThrough_left (L := L) _)
      ((lineThrough_symm (L := L) hIB₁).symm ▸ (lineThrough_parallel_parallelThrough hAP₁.symm
        (lineMulStep1_mem_parallel_IB₁ hB₁ A)
        (mem_parallelThrough A.point (directionOf P (lineThrough (L := L) hIB₁)))).symm)
      (lineThrough_parallel_parallelThrough hAP₂
        (mem_parallelThrough A.point (directionOf P (lineThrough (L := L) hIB₂)))
        (lineMulStep1_mem_parallel_IB₁ hB₂ A)).symm
  have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
  have hBB₂ := ne_of_mem_of_not_mem B.mem_line hB₂
  have hC₁P₁ := ne_of_mem_of_not_mem C₁.mem_line hP₁_not_F
  have hC₁P₂ := ne_of_mem_of_not_mem C₁.mem_line hP₂_not_F
  have hBC₁ : B.point ≠ C₁.point :=
    fun h ↦ lineMulAux_ne_right hB₁ hA1 hB0 (LineCoord.ext h.symm)
  have hpar_B₂B_P₂C₁ : Parallel P
      (lineThrough (L := L) hBB₂.symm)
      (lineThrough (L := L) hC₁P₂.symm) :=
    desargues_central_side hl_ne.symm hl1F hl2F
      (mem_lineThrough_right (L := L) _) (lineMulStep1_mem_OB₁ hB₂ A)
      (mem_lineThrough_right (L := L) _) (lineMulStep1_mem_OB₁ hB₁ A)
      B.mem_line C₁.mem_line
      hP₂_ne_B₂.symm hP₁_ne_B₁.symm hBC₁
      hB₁B₂.symm hBB₁.symm hBB₂.symm
      hP₁P₂.symm hC₁P₁.symm hC₁P₂.symm
      (mem_lineThrough_left (L := L) _) (mem_lineThrough_left (L := L) _) F.origin_mem
      ((lineThrough_symm (L := L) hB₁B₂).symm ▸
        (lineThrough_symm (L := L) hP₁P₂).symm ▸ hpar_B₁B₂_P₁P₂)
      ((lineThrough_symm (L := L) hBB₁).symm ▸
        (lineThrough_parallel_parallelThrough hC₁P₁.symm
          (mem_parallelThrough P₁ (directionOf P (lineThrough (L := L) hBB₁)))
          (lineMulAux_mem_parallel hB₁ A B)).symm)
  refine (eq_lineMulAux_iff hB₂).mpr ?_
  have hpar := hpar_B₂B_P₂C₁.symm.trans
    (lineThrough_parallel_of_mem hBB₂.symm
      (mem_lineThrough_right (L := L) hBB₂) (mem_lineThrough_left (L := L) hBB₂))
  have hl_eq : lineThrough (L := L) hC₁P₂.symm =
      parallelThrough P₂ (directionOf P (lineThrough (L := L) hBB₂)) :=
    eq_parallelThrough_iff.mpr
      ⟨mem_lineThrough_left (L := L) hC₁P₂.symm, directionOf_eq_iff.mpr hpar⟩
  rw [← hl_eq]; exact mem_lineThrough_right (L := L) hC₁P₂.symm

/-- Independence of `lineMulAux` from the choice of auxiliary point `B₁ ∉ F.line`
(Section 1.2, Multiplication Algorithm), proven via Central Desargues with center `F.origin`. -/
theorem lineMulAux_indep {F : LineFrame P L} {B₁ B₂ : P}
    (hB₁ : B₁ ∉ F.line) (hB₂ : B₂ ∉ F.line) (A B : LineCoord F) :
    lineMulAux hB₁ A B = lineMulAux hB₂ A B := by
  let lOB₁ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁)
  let lOB₂ := lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₂)
  by_cases hl_ne : lOB₁ ≠ lOB₂
  · exact lineMulAux_indep_of_line_ne hB₁ hB₂ hl_ne A B
  · push Not at hl_ne
    obtain ⟨X₃, hX₃_notF, hl₃_ne_1⟩ := exists_aux_ray_ne F B₁ hB₁
    have hl₃_ne_1' :
        lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hX₃_notF) ≠ lOB₁ := hl₃_ne_1.symm
    have hl₃_ne_2' :
        lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hX₃_notF) ≠ lOB₂ :=
      fun heq ↦ hl₃_ne_1' (heq.trans hl_ne.symm)
    exact (lineMulAux_indep_of_line_ne hB₁ hX₃_notF hl₃_ne_1'.symm A B).trans
      (lineMulAux_indep_of_line_ne hB₂ hX₃_notF hl₃_ne_2'.symm A B).symm

private lemma lineAddAux_indep_of_not_mem_parallel {F : LineFrame P L} {B₁ B₂ : P}
    (hB₁ : B₁ ∉ F.line) (hB₂ : B₂ ∉ F.line)
    (hB₂_not_m₁ : B₂ ∉ parallelThrough B₁ (directionOf P F.line))
    (A B : LineCoord F) :
    lineAddAux hB₁ A B = lineAddAux hB₂ A B := by
  rcases eq_or_ne A 0 with rfl | hA0
  · simp
  rcases eq_or_ne B 0 with rfl | hB0
  · simp
  have hAO : A.point ≠ F.origin := fun h ↦ hA0 (LineCoord.ext h)
  let m₁ := parallelThrough B₁ (directionOf P F.line)
  let m₂ := parallelThrough B₂ (directionOf P F.line)
  have hm₁m₂_ne : m₁ ≠ m₂ := by
    intro heq
    have hm : B₂ ∈ m₁ := by rw [heq]; exact mem_parallelThrough _ _
    exact hB₂_not_m₁ hm
  have hFm₁_ne : F.line ≠ m₁ := fun heq ↦ hB₁ (heq ▸ mem_parallelThrough _ _)
  have hFm₂_ne : F.line ≠ m₂ := fun heq ↦ hB₂ (heq ▸ mem_parallelThrough _ _)
  have hpar_Fm₁ : Parallel P F.line m₁ := (parallel_parallelThrough_self B₁ F.line).symm
  have hpar_Fm₂ : Parallel P F.line m₂ := (parallel_parallelThrough_self B₂ F.line).symm
  have hpar_m₁m₂ : Parallel P m₁ m₂ :=
    (parallel_parallelThrough_self B₁ F.line).trans (parallel_parallelThrough_self B₂ F.line).symm
  have hB₁B₂ : B₁ ≠ B₂ := fun h ↦ hB₂_not_m₁ (h ▸ mem_parallelThrough _ _)
  have hP₁B₁ := lineAddStep1_ne_aux hB₁ hA0
  have hP₂B₂ := lineAddStep1_ne_aux hB₂ hA0
  have hP₁A : lineAddStep1 hB₁ A ≠ A.point :=
    (ne_of_mem_of_not_mem A.mem_line (lineAddStep1_not_mem_line hB₁ A)).symm
  have hP₂A : lineAddStep1 hB₂ A ≠ A.point :=
    (ne_of_mem_of_not_mem A.mem_line (lineAddStep1_not_mem_line hB₂ A)).symm
  let P₁ := lineAddStep1 hB₁ A
  let P₂ := lineAddStep1 hB₂ A
  let C₁ := lineAddAux hB₁ A B
  have hP₁P₂ : P₁ ≠ P₂ := by
    intro heq
    have hP₂_m₁ : P₂ ∈ m₂ := lineAddStep1_mem_parallel_line hB₂ A
    rw [← heq] at hP₂_m₁
    exact hm₁m₂_ne (hpar_m₁m₂.eq_of_mem (lineAddStep1_mem_parallel_line hB₁ A) hP₂_m₁)
  have hC₁B : C₁.point ≠ B.point :=
    fun h ↦ lineAddAux_ne_right hB₁ hA0 (LineCoord.ext h)
  have hC₁P₁ : C₁.point ≠ P₁ :=
    ne_of_mem_of_not_mem C₁.mem_line (lineAddStep1_not_mem_line hB₁ A)
  have hC₁P₂ : C₁.point ≠ P₂ :=
    ne_of_mem_of_not_mem C₁.mem_line (lineAddStep1_not_mem_line hB₂ A)
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hOB₂ := ne_of_mem_of_not_mem F.origin_mem hB₂
  have hpar_B₁B₂_P₁P₂ :
      Parallel P (lineThrough (L := L) hB₁B₂) (lineThrough (L := L) hP₁P₂) := by
    have hsym := desargues_parallel_side hFm₂_ne.symm hFm₁_ne hm₁m₂_ne.symm
      (mem_parallelThrough _ _) (lineAddStep1_mem_parallel_line hB₂ A)
      F.origin_mem A.mem_line
      (mem_parallelThrough _ _) (lineAddStep1_mem_parallel_line hB₁ A)
      hP₂B₂.symm hAO.symm hP₁B₁.symm
      hOB₂.symm hOB₁ hB₁B₂.symm
      hP₂A hP₁A.symm hP₁P₂.symm
      hpar_Fm₂.symm hpar_Fm₁
      ((lineThrough_symm (L := L) hOB₂).symm ▸ (lineThrough_parallel_parallelThrough hP₂A
        (lineAddStep1_mem_parallel_OB₁ hB₂ A)
        (mem_parallelThrough A.point (directionOf P (lineThrough (L := L) hOB₂)))).symm)
      (lineThrough_parallel_parallelThrough hP₁A.symm
        (mem_parallelThrough A.point (directionOf P (lineThrough (L := L) hOB₁)))
        (lineAddStep1_mem_parallel_OB₁ hB₁ A)).symm
    rw [lineThrough_symm (L := L) hB₁B₂, lineThrough_symm (L := L) hP₁P₂] at hsym
    exact hsym
  have hBB₁ := ne_of_mem_of_not_mem B.mem_line hB₁
  have hBB₂ := ne_of_mem_of_not_mem B.mem_line hB₂
  have hpar_BB₂_C₁P₂ : Parallel P
      (lineThrough (L := L) hBB₂)
      (lineThrough (L := L) hC₁P₂) :=
    desargues_parallel_side hFm₁_ne hm₁m₂_ne hFm₂_ne
      B.mem_line C₁.mem_line
      (mem_parallelThrough _ _) (lineAddStep1_mem_parallel_line hB₁ A)
      (mem_parallelThrough _ _) (lineAddStep1_mem_parallel_line hB₂ A)
      hC₁B.symm hP₁B₁.symm hP₂B₂.symm
      hBB₁ hB₁B₂ hBB₂
      hC₁P₁ hP₁P₂ hC₁P₂
      hpar_Fm₁ hpar_m₁m₂
      (lineThrough_parallel_parallelThrough hC₁P₁
        (lineAddAux_mem_parallel hB₁ A B)
        (mem_parallelThrough P₁ (directionOf P (lineThrough (L := L) hBB₁)))).symm
      hpar_B₁B₂_P₁P₂
  refine (eq_lineAddAux_iff hB₂).mpr ?_
  have hl_BB₂ : lineThrough (L := L) hBB₂ =
      parallelThrough B₂ (directionOf P (lineThrough (L := L) hBB₂)) :=
    eq_parallelThrough_iff.mpr ⟨mem_lineThrough_right (L := L) hBB₂, rfl⟩
  have hB_mem : B.point ∈ parallelThrough B₂ (directionOf P (lineThrough (L := L) hBB₂)) := by
    rw [← hl_BB₂]; exact mem_lineThrough_left (L := L) hBB₂
  have hpar := hpar_BB₂_C₁P₂.symm.trans
    (lineThrough_parallel_parallelThrough hBB₂ hB_mem (mem_parallelThrough B₂ _))
  have hl_eq : lineThrough (L := L) hC₁P₂ =
      parallelThrough P₂ (directionOf P (lineThrough (L := L) hBB₂)) :=
    eq_parallelThrough_iff.mpr
      ⟨mem_lineThrough_right (L := L) hC₁P₂, directionOf_eq_iff.mpr hpar⟩
  rw [← hl_eq]; exact mem_lineThrough_left (L := L) hC₁P₂

/-- Independence of `lineAddAux` from the choice of auxiliary point `B₁ ∉ F.line`
(Section 1.2, Addition Algorithm), proven via Parallel Desargues. -/
theorem lineAddAux_indep {F : LineFrame P L} {B₁ B₂ : P}
    (hB₁ : B₁ ∉ F.line) (hB₂ : B₂ ∉ F.line) (A B : LineCoord F) :
    lineAddAux hB₁ A B = lineAddAux hB₂ A B := by
  by_cases hB₂_not_m₁ : B₂ ∉ parallelThrough B₁ (directionOf P F.line)
  · exact lineAddAux_indep_of_not_mem_parallel hB₁ hB₂ hB₂_not_m₁ A B
  · push Not at hB₂_not_m₁
    rcases eq_or_ne A 0 with rfl | hA0
    · simp
    rcases eq_or_ne B 0 with rfl | hB0
    · simp
    by_cases h_two : ∀ X : LineCoord F, X = 0 ∨ X = 1
    · rcases h_two A with rfl | rfl
      · exact absurd rfl hA0
      rcases h_two B with rfl | rfl
      · exact absurd rfl hB0
      have h_one_one : ∀ {X : P} (hX : X ∉ F.line), lineAddAux hX 1 1 = 0 := by
        intro X hX
        rcases h_two (lineAddAux hX 1 1) with h0 | h1
        · exact h0
        · exfalso
          have hIX := ne_of_mem_of_not_mem F.unit_mem hX
          have hm := lineAddAux_mem_parallel hX 1 1
          rw [congrArg LineCoord.point h1] at hm
          have hpar := parallel_parallelThrough_self (lineAddStep1 hX 1) (lineThrough (L := L) hIX)
          have heq := hpar.eq_of_mem hm (mem_lineThrough_left (L := L) hIX)
          have hX_mem : X ∈ parallelThrough (lineAddStep1 hX 1)
              (directionOf P (lineThrough (L := L) hIX)) := by
            rw [heq]; exact mem_lineThrough_right (L := L) hIX
          have hstep1_ne_X := lineAddStep1_ne_aux hX
            (fun (h : (1 : LineCoord F) = 0) ↦ F.origin_ne_unit (congrArg LineCoord.point h).symm)
          have hl2 : parallelThrough (lineAddStep1 hX 1)
              (directionOf P (lineThrough (L := L) hIX)) =
              parallelThrough X (directionOf P F.line) :=
            (lineThrough_eq_of_mem hstep1_ne_X (mem_parallelThrough _ _) hX_mem).symm.trans
              (lineThrough_eq_of_mem hstep1_ne_X (lineAddStep1_mem_parallel_line hX 1)
                (mem_parallelThrough _ _))
          have hI_mem : F.unit ∈ parallelThrough X (directionOf P F.line) := by
            rw [← hl2]; exact hm
          exact hX ((parallel_parallelThrough_self X F.line).eq_of_mem
            hI_mem F.unit_mem ▸ mem_parallelThrough _ _)
      exact (h_one_one hB₁).trans (h_one_one hB₂).symm
    · push Not at h_two
      obtain ⟨C, hC0, hC1⟩ := h_two
      obtain ⟨B₃, hB₃_not_F, hB₃_not_m₁⟩ := exists_aux_not_mem_parallel F B₁ hB₁ C hC0 hC1
      have hm₁_eq_m₂ :
          parallelThrough B₁ (directionOf P F.line) = parallelThrough B₂ (directionOf P F.line) :=
        eq_parallelThrough_iff.mpr ⟨hB₂_not_m₁, directionOf_parallelThrough _ _⟩
      exact (lineAddAux_indep_of_not_mem_parallel hB₁ hB₃_not_F hB₃_not_m₁ A B).trans
        (lineAddAux_indep_of_not_mem_parallel hB₂ hB₃_not_F (hm₁_eq_m₂ ▸ hB₃_not_m₁) A B).symm

end OperationIndependence

section AlgebraicInstances

variable {P L : Type*} [Membership P L] [AffinePlane P L]

/-- Auxiliary point `B₁ ∉ F.line` chosen canonically from `exists_not_mem_line`. -/
noncomputable def defaultAuxPoint (F : LineFrame P L) : P :=
  (exists_not_mem_line (P := P) F.line).choose

lemma defaultAuxPoint_not_mem (F : LineFrame P L) : defaultAuxPoint F ∉ F.line :=
  (exists_not_mem_line (P := P) F.line).choose_spec

/-- Geometric addition on `LineCoord F`. -/
noncomputable instance LineCoord.instAdd {F : LineFrame P L} : Add (LineCoord F) where
  add A B := lineAddAux (defaultAuxPoint_not_mem F) A B

/-- Geometric multiplication on `LineCoord F`. -/
noncomputable instance LineCoord.instMul {F : LineFrame P L} : Mul (LineCoord F) where
  mul A B := lineMulAux (defaultAuxPoint_not_mem F) A B

/-- Geometric additive inverse `-A` on `LineCoord F` constructed via an auxiliary point
`B₁ ∉ F.line`. -/
noncomputable def lineNegAux {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) : LineCoord F where
  point :=
    let Q := AffinePlane.interPoint
      (not_parallel_parallelThrough_parallelThrough
        (directionOf_lineThrough_ne_of_not_mem A.mem_line hB₁).symm B₁ F.origin)
    AffinePlane.interPoint
      (not_parallel_parallelThrough
        (directionOf_lineThrough_ne_of_not_mem F.origin_mem hB₁) Q)
  mem_line := AffinePlane.interPoint_mem_right _

/-- Geometric additive inverse on `LineCoord F`. -/
noncomputable instance LineCoord.instNeg {F : LineFrame P L} : Neg (LineCoord F) where
  neg A := lineNegAux (defaultAuxPoint_not_mem F) A

/-- Geometric multiplicative inverse `A⁻¹` on `LineCoord F` (`0⁻¹ = 0`). -/
noncomputable def lineInvAux {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A : LineCoord F) : LineCoord F := by
  classical
  exact if hA : A = 0 then 0
  else
    have hnot_par : ¬ Parallel P
        (parallelThrough B₁ (directionOf P
          (lineThrough (L := L) (lineMulStep1_ne_unit_of_ne_zero hB₁ hA).symm))) F.line :=
      not_parallel_parallelThrough
        (directionOf_lineThrough_ne_of_not_mem F.unit_mem (lineMulStep1_not_mem_line hB₁ hA)) B₁
    ⟨AffinePlane.interPoint hnot_par, AffinePlane.interPoint_mem_right hnot_par⟩

lemma lineInvAux_mem_parallel {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    {A : LineCoord F} (hA : A ≠ 0) :
    (lineInvAux hB₁ A).point ∈
      parallelThrough B₁
        (directionOf P (lineThrough (L := L) (lineMulStep1_ne_unit_of_ne_zero hB₁ hA).symm)) := by
  classical
  unfold lineInvAux
  split_ifs with h_eq
  · exact absurd h_eq hA
  · exact AffinePlane.interPoint_mem_left
      (not_parallel_parallelThrough
        (directionOf_lineThrough_ne_of_not_mem F.unit_mem (lineMulStep1_not_mem_line hB₁ hA)) B₁)

/-- Geometric multiplicative inverse on `LineCoord F`. -/
noncomputable instance LineCoord.instInv {F : LineFrame P L} : Inv (LineCoord F) where
  inv A := lineInvAux (defaultAuxPoint_not_mem F) A

@[simp] lemma lineCoord_zero_add {F : LineFrame P L} (B : LineCoord F) : 0 + B = B :=
  lineAddAux_zero_left _ B

@[simp] lemma lineCoord_add_zero {F : LineFrame P L} (A : LineCoord F) : A + 0 = A :=
  lineAddAux_zero_right _ A

@[simp] lemma lineCoord_zero_mul {F : LineFrame P L} (B : LineCoord F) : 0 * B = 0 :=
  lineMulAux_zero_left _ B

@[simp] lemma lineCoord_mul_zero {F : LineFrame P L} (A : LineCoord F) : A * 0 = 0 :=
  lineMulAux_zero_right _ A

@[simp] lemma lineCoord_one_mul {F : LineFrame P L} (B : LineCoord F) : 1 * B = B :=
  lineMulAux_one_left _ B

@[simp] lemma lineCoord_mul_one {F : LineFrame P L} (A : LineCoord F) : A * 1 = A :=
  lineMulAux_one_right _ A

lemma lineCoord_neg_add_cancel {F : LineFrame P L} (A : LineCoord F) : -A + A = 0 := by
  let B₁ := defaultAuxPoint F
  let hB₁ := defaultAuxPoint_not_mem F
  let Q := AffinePlane.interPoint
    (not_parallel_parallelThrough_parallelThrough
      (directionOf_lineThrough_ne_of_not_mem A.mem_line hB₁).symm B₁ F.origin)
  have hQ_m : Q ∈ parallelThrough B₁ (directionOf P F.line) :=
    AffinePlane.interPoint_mem_left _
  have hQ_AB₁ : Q ∈ parallelThrough F.origin
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem A.mem_line hB₁))) :=
    AffinePlane.interPoint_mem_right _
  have hstep1 : lineAddStep1 hB₁ (-A) = Q := by
    refine ((AffinePlane.eq_interPoint_iff _).mpr ⟨hQ_m, ?_⟩).symm
    have h_neg_mem : (-A).point ∈ parallelThrough Q
        (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁))) :=
      AffinePlane.interPoint_mem_left
        (not_parallel_parallelThrough (directionOf_lineThrough_ne_of_not_mem F.origin_mem hB₁) Q)
    have hl : parallelThrough (-A).point
        (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁))) =
        parallelThrough Q
          (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem F.origin_mem hB₁))) :=
      (eq_parallelThrough_iff.mpr ⟨h_neg_mem, directionOf_parallelThrough _ _⟩).symm
    rw [hl]; exact mem_parallelThrough _ _
  refine ((eq_lineAddAux_iff hB₁).mpr ?_).symm
  rw [hstep1]
  have hl_Q : parallelThrough Q
      (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem A.mem_line hB₁))) =
      parallelThrough F.origin
        (directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem A.mem_line hB₁))) :=
    (eq_parallelThrough_iff.mpr ⟨hQ_AB₁, directionOf_parallelThrough _ _⟩).symm
  rw [hl_Q]; exact mem_parallelThrough _ _

lemma lineCoord_mul_inv_cancel {F : LineFrame P L} {A : LineCoord F} (hA : A ≠ 0) :
    A * A⁻¹ = 1 := by
  let B₁ := defaultAuxPoint F
  let hB₁ := defaultAuxPoint_not_mem F
  let P₁ := lineMulStep1 hB₁ A
  have hP₁_ne_I : P₁ ≠ F.unit := lineMulStep1_ne_unit_of_ne_zero hB₁ hA
  have hinv_mem : (A⁻¹).point ∈ parallelThrough B₁
      (directionOf P (lineThrough (L := L) hP₁_ne_I.symm)) :=
    lineInvAux_mem_parallel hB₁ hA
  have hinv_ne_B₁ : (A⁻¹).point ≠ B₁ := by
    intro heq
    have hm : B₁ ∈ F.line := heq ▸ (A⁻¹).mem_line
    exact hB₁ hm
  have hl_eq : lineThrough (L := L) (ne_of_mem_of_not_mem (A⁻¹).mem_line hB₁) =
      parallelThrough B₁ (directionOf P (lineThrough (L := L) hP₁_ne_I.symm)) :=
    lineThrough_eq_of_mem hinv_ne_B₁ hinv_mem (mem_parallelThrough _ _)
  have hdir : directionOf P (lineThrough (L := L) (ne_of_mem_of_not_mem (A⁻¹).mem_line hB₁)) =
      directionOf P (lineThrough (L := L) hP₁_ne_I.symm) :=
    (congrArg (directionOf P) hl_eq).trans (directionOf_parallelThrough _ _)
  refine ((eq_lineMulAux_iff hB₁).mpr ?_).symm
  dsimp only [LineCoord.one_point]
  rw [hdir]
  have hl_P₁ : parallelThrough P₁ (directionOf P (lineThrough (L := L) hP₁_ne_I.symm)) =
      lineThrough (L := L) hP₁_ne_I.symm :=
    (eq_parallelThrough_iff.mpr ⟨mem_lineThrough_right (L := L) hP₁_ne_I.symm, rfl⟩).symm
  rw [hl_P₁]; exact mem_lineThrough_left (L := L) hP₁_ne_I.symm

lemma add_eq_lineAddAux [IsDesarguesian P L] {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A B : LineCoord F) : A + B = lineAddAux hB₁ A B :=
  lineAddAux_indep (defaultAuxPoint_not_mem F) hB₁ A B

lemma mul_eq_lineMulAux [IsDesarguesian P L] {F : LineFrame P L} {B₁ : P} (hB₁ : B₁ ∉ F.line)
    (A B : LineCoord F) : A * B = lineMulAux hB₁ A B :=
  lineMulAux_indep (defaultAuxPoint_not_mem F) hB₁ A B

end AlgebraicInstances

end Papers.arxiv_2211_16055
