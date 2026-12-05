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

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.Configuration.Tactical

/-!
# Desargues Affine Planes, Dilatations, and Translations

Foundational incidence, parallelism, Desargues' axiom, dilatations, and translations for
Desargues affine planes `(P, L)` built on `Configuration.AffinePlane` and
`Configuration.Collineation`.

## Main declarations

- `Papers.«arxiv-2209.02636».joinLine`, `Papers.«arxiv-2209.02636».interLine`,
  `Papers.«arxiv-2209.02636».parallelLineThrough`, `Papers.«arxiv-2209.02636».Collinear3`,
  `exists_point_not_mem`:
  joining lines, line intersections, parallel lines through a point, three-point collinearity,
  and existence of off-line points.
- `Papers.«arxiv-2209.02636».IsDesarguesian`, `Papers.«arxiv-2209.02636».IsDesarguesAffinePlane`:
  Desarguesian triangle configurations and Desargues affine planes.
- `Papers.«arxiv-2209.02636».IsDilatation`, `Papers.«arxiv-2209.02636».IsTranslation`,
  `Papers.«arxiv-2209.02636».dilatationSubgroup`, `Papers.«arxiv-2209.02636».translationSubgroup`:
  dilatations, translations, and their group structure.

## Source correspondence

- `ZakaPeters-ratio-transforms-R13-04Sept.2022.tex` (`arXiv:2209.02636v1`), Section 1:
  - Definition 1 (affine plane, lines 129–139): `Configuration.AffinePlane`.
  - Desargues' Axiom & Notation 1 (lines 141–164, Fig. 1): `IsDesarguesian`,
    `IsDesarguesAffinePlane`.
  - Definitions of dilatation and translation (lines 206–212): `IsDilatation`, `IsTranslation`.
  - Group and normal subgroup properties of dilatations and translations (lines 219–230):
    `dilatationSubgroup`, `translationSubgroup`, `translationSubgroup_normal_in_dilatation`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02636

open Configuration

section CollinearityDefs

/-- Three points are collinear if there exists a line containing all three. -/
def Collinear3 (P L : Type*) [Membership P L] (p₁ p₂ p₃ : P) : Prop :=
  ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l

/-- Definitional unfolding of `Collinear3`. -/
lemma collinear3_def {P L : Type*} [Membership P L] (p₁ p₂ p₃ : P) :
    Collinear3 P L p₁ p₂ p₃ = ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := rfl

/-- Characterization of `Collinear3`. -/
@[simp, grind =] lemma collinear3_iff {P L : Type*} [Membership P L] {p₁ p₂ p₃ : P} :
    Collinear3 P L p₁ p₂ p₃ ↔ ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l := Iff.rfl

end CollinearityDefs

section AffinePlaneGeometry

variable {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]

/-- The unique line passing through two distinct points `p₁ ≠ p₂`. -/
noncomputable def joinLine {p₁ p₂ : P} (h : p₁ ≠ p₂) : L :=
  (AffinePlane.existsUnique_line (L := L) h).choose

variable {L}

/-- Definitional unfolding of `joinLine`. -/
lemma joinLine_def {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    joinLine L h = (AffinePlane.existsUnique_line (L := L) h).choose := rfl

/-- The first endpoint lies on `joinLine L h`. -/
@[simp] lemma left_mem_joinLine {p₁ p₂ : P} (h : p₁ ≠ p₂) : p₁ ∈ joinLine L h :=
  (AffinePlane.existsUnique_line (L := L) h).choose_spec.1.1

/-- The second endpoint lies on `joinLine L h`. -/
@[simp] lemma right_mem_joinLine {p₁ p₂ : P} (h : p₁ ≠ p₂) : p₂ ∈ joinLine L h :=
  (AffinePlane.existsUnique_line (L := L) h).choose_spec.1.2

/-- Uniqueness characterization of `joinLine`. -/
lemma joinLine_unique {p₁ p₂ : P} (h : p₁ ≠ p₂) {l : L} (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) :
    l = joinLine L h :=
  (AffinePlane.existsUnique_line (L := L) h).choose_spec.2 l ⟨h₁, h₂⟩

/-- `joinLine` is symmetric in its two distinct endpoints. -/
lemma joinLine_symm {p₁ p₂ : P} (h : p₁ ≠ p₂) :
    joinLine L h = joinLine L h.symm :=
  (joinLine_unique h (right_mem_joinLine h.symm) (left_mem_joinLine h.symm)).symm

/-- Any line containing two distinct points `p₁, p₂` equals `joinLine L h`. -/
lemma eq_joinLine_of_mem {p₁ p₂ : P} {l : L} (h : p₁ ≠ p₂) (h₁ : p₁ ∈ l) (h₂ : p₂ ∈ l) :
    joinLine L h = l :=
  (joinLine_unique h h₁ h₂).symm

/-- If `q ∉ l` and `p ∈ l`, then `joinLine L hpq ≠ l`. -/
lemma joinLine_ne_of_not_mem {p q : P} {l : L} (hp : p ∈ l) (hq : q ∉ l) :
    joinLine L (show p ≠ q from fun e ↦ hq (e ▸ hp)) ≠ l :=
  fun e ↦ hq (e ▸ right_mem_joinLine _)

/-- The unique intersection point of two non-parallel lines `l₁, l₂`. -/
noncomputable def interLine {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) : P :=
  AffinePlane.interPoint h

/-- Definitional unfolding of `interLine`. -/
lemma interLine_def {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) :
    interLine h = AffinePlane.interPoint h := rfl

/-- `interLine h` lies on the first line. -/
@[simp] lemma interLine_mem_left {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) :
    interLine h ∈ l₁ :=
  AffinePlane.interPoint_mem_left h

/-- `interLine h` lies on the second line. -/
@[simp] lemma interLine_mem_right {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) :
    interLine h ∈ l₂ :=
  AffinePlane.interPoint_mem_right h

/-- Uniqueness characterization of `interLine`. -/
lemma interLine_unique {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) {p : P}
    (h₁ : p ∈ l₁) (h₂ : p ∈ l₂) : p = interLine h :=
  (AffinePlane.eq_interPoint_iff h).mpr ⟨h₁, h₂⟩

/-- `interLine` is symmetric in its two non-parallel lines. -/
lemma interLine_symm {l₁ l₂ : L} (h : ¬ Parallel P l₁ l₂) :
    interLine h = interLine (fun hp ↦ h hp.symm) :=
  interLine_unique (fun hp ↦ h hp.symm)
    (interLine_mem_right h) (interLine_mem_left h)

/-- The unique line passing through `p` parallel to `l`. -/
noncomputable def parallelLineThrough (p : P) (l : L) : L :=
  parallelThrough p (directionOf P l)

/-- Definitional unfolding of `parallelLineThrough`. -/
lemma parallelLineThrough_def (p : P) (l : L) :
    parallelLineThrough p l = parallelThrough p (directionOf P l) := rfl

/-- `p` lies on `parallelLineThrough p l`. -/
@[simp] lemma mem_parallelLineThrough (p : P) (l : L) : p ∈ parallelLineThrough p l :=
  mem_parallelThrough p (directionOf P l)

/-- `parallelLineThrough p l` is parallel to `l`. -/
lemma parallel_parallelLineThrough (p : P) (l : L) :
    Parallel P (parallelLineThrough p l) l :=
  directionOf_eq_iff.mp (directionOf_parallelThrough p (directionOf P l))

/-- Uniqueness characterization of `parallelLineThrough`. -/
lemma parallelLineThrough_unique {p : P} {l m : L} (hpm : p ∈ m) (hpar : Parallel P l m) :
    m = parallelLineThrough p l :=
  eq_parallelThrough_iff.mpr ⟨hpm, (directionOf_eq_iff.mpr hpar).symm⟩

/-- If `p ∈ l`, then `parallelLineThrough p l = l`. -/
lemma parallelLineThrough_eq_self {p : P} {l : L} (hp : p ∈ l) :
    parallelLineThrough p l = l :=
  (parallelLineThrough_unique hp (Parallel.refl l)).symm

/-- Taking the parallel through `p` to a parallel line yields the same line. -/
lemma parallelLineThrough_eq_of_parallel {p : P} {l₁ l₂ : L} (hpar : Parallel P l₁ l₂) :
    parallelLineThrough p l₁ = parallelLineThrough p l₂ :=
  parallelLineThrough_unique (mem_parallelLineThrough p l₁)
    (hpar.symm.trans (parallel_parallelLineThrough p l₁).symm)

/-- If `l₁` and `l₂` are not parallel, neither are `parallelLineThrough p l₁` and
`parallelLineThrough q l₂`. -/
lemma not_parallel_parallelLineThrough {l₁ l₂ : L} (hnp : ¬ Parallel P l₁ l₂) (p q : P) :
    ¬ Parallel P (parallelLineThrough p l₁) (parallelLineThrough q l₂) :=
  fun hpar ↦ hnp ((parallel_parallelLineThrough p l₁).symm.trans
    (hpar.trans (parallel_parallelLineThrough q l₂)))

/-- For `p₁ ≠ p₂`, `Collinear3 P L p₁ p₂ p₃` holds iff `p₃ ∈ joinLine L h`. -/
lemma collinear3_iff_mem_joinLine {p₁ p₂ p₃ : P} (h : p₁ ≠ p₂) :
    Collinear3 P L p₁ p₂ p₃ ↔ p₃ ∈ joinLine L h :=
  ⟨fun ⟨_, h₁, h₂, h₃⟩ ↦ eq_joinLine_of_mem h h₁ h₂ ▸ h₃,
   fun h₃ ↦ ⟨joinLine L h, left_mem_joinLine h, right_mem_joinLine h, h₃⟩⟩

/-- For any two non-parallel lines `l₁, l₂`, there exists a point lying on neither `l₁` nor `l₂`. -/
theorem exists_point_not_mem_union_of_not_parallel {l₁ l₂ : L} (hnp : ¬ Parallel P l₁ l₂) :
    ∃ p : P, p ∉ l₁ ∧ p ∉ l₂ := by
  classical
  let O := interLine hnp
  have hO₁ : O ∈ l₁ := interLine_mem_left hnp
  have hO₂ : O ∈ l₂ := interLine_mem_right hnp
  obtain ⟨x₁, y₁, hxy₁, hx₁, hy₁⟩ := AffinePlane.exists_pair_mem_line (P := P) l₁
  obtain ⟨A, hAO, hAl₁⟩ : ∃ A : P, A ≠ O ∧ A ∈ l₁ :=
    if h : x₁ = O then ⟨y₁, fun e ↦ hxy₁ (h.trans e.symm), hy₁⟩ else ⟨x₁, h, hx₁⟩
  obtain ⟨x₂, y₂, hxy₂, hx₂, hy₂⟩ := AffinePlane.exists_pair_mem_line (P := P) l₂
  obtain ⟨B, hBO, hBl₂⟩ : ∃ B : P, B ≠ O ∧ B ∈ l₂ :=
    if h : x₂ = O then ⟨y₂, fun e ↦ hxy₂ (h.trans e.symm), hy₂⟩ else ⟨x₂, h, hx₂⟩
  have hl₁₂ : l₁ ≠ l₂ := fun e ↦ hnp (e ▸ Parallel.refl l₁)
  have hAnl₂ : A ∉ l₂ := fun hAl₂ ↦ hAO (PartialLinear.eq_of_ne_line hl₁₂ hAl₁ hO₁ hAl₂ hO₂)
  have hBnl₁ : B ∉ l₁ := fun hBl₁ ↦ hBO (PartialLinear.eq_of_ne_line hl₁₂ hBl₁ hO₁ hBl₂ hO₂)
  let C := interLine (not_parallel_parallelLineThrough hnp B A)
  refine ⟨C, fun hCl₁ ↦ hBnl₁ ?_, fun hCl₂ ↦ hAnl₂ ?_⟩
  · have heq := (parallel_parallelLineThrough B l₁).eq_of_mem
      (interLine_mem_left (not_parallel_parallelLineThrough hnp B A)) hCl₁
    exact heq ▸ mem_parallelLineThrough B l₁
  · have heq := (parallel_parallelLineThrough A l₂).eq_of_mem
      (interLine_mem_right (not_parallel_parallelLineThrough hnp B A)) hCl₂
    exact heq ▸ mem_parallelLineThrough A l₂

/-- Every line in an affine plane has at least one point outside it. -/
theorem exists_point_not_mem (l : L) : ∃ p : P, p ∉ l :=
  Nondegenerate.exists_point l

end AffinePlaneGeometry

section DesarguesAxiom

/-- Two triangles `(A, B, C)` and `(A', B', C')` are *Desarguesian* (perspective from a point or
parallel axis direction, with two pairs of corresponding sides parallel and distinct). -/
structure IsDesarguesian {P : Type*} (L : Type*) [Membership P L] [AffinePlane P L]
    (A B C A' B' C' : P) : Prop where
  ab_ne : A ≠ B
  bc_ne : B ≠ C
  ac_ne : A ≠ C
  a'b'_ne : A' ≠ B'
  b'c'_ne : B' ≠ C'
  a'c'_ne : A' ≠ C'
  aa'_ne : A ≠ A'
  bb'_ne : B ≠ B'
  cc'_ne : C ≠ C'
  lines_distinct_ab : joinLine L aa'_ne ≠ joinLine L bb'_ne
  lines_distinct_bc : joinLine L bb'_ne ≠ joinLine L cc'_ne
  lines_distinct_ac : joinLine L aa'_ne ≠ joinLine L cc'_ne
  perspective :
    (Parallel P (joinLine L aa'_ne) (joinLine L bb'_ne) ∧
      Parallel P (joinLine L bb'_ne) (joinLine L cc'_ne)) ∨
    (∃ O : P, O ∈ joinLine L aa'_ne ∧
      O ∈ joinLine L bb'_ne ∧ O ∈ joinLine L cc'_ne)
  parallel_ab : Parallel P (joinLine L ab_ne) (joinLine L a'b'_ne)
  distinct_ab : joinLine L ab_ne ≠ joinLine L a'b'_ne
  parallel_bc : Parallel P (joinLine L bc_ne) (joinLine L b'c'_ne)
  distinct_bc : joinLine L bc_ne ≠ joinLine L b'c'_ne

/-- A *Desargues affine plane* is a combinatorial affine plane satisfying Desargues' axiom:
whenever triangles `ABC` and `A'B'C'` are Desarguesian, their third sides `AC` and `A'C'` are
parallel. -/
class IsDesarguesAffinePlane (P L : Type*) [Membership P L] : Prop extends AffinePlane P L where
  desargues : ∀ {A B C A' B' C' : P} (h : IsDesarguesian L A B C A' B' C'),
    Parallel P (joinLine L h.ac_ne) (joinLine L h.a'c'_ne)

end DesarguesAxiom

section DilatationsAndTranslationsDefs

variable {P L : Type*} [Membership P L]

/-- A *dilatation* of an affine plane `(P, L)` is a collineation `δ` mapping every line to a
parallel line (`δ(l) ∥ l`). -/
def IsDilatation (δ : Collineation P L) : Prop :=
  ∀ l : L, Parallel P (δ.lineEquiv l) l

/-- Definitional unfolding of `IsDilatation`. -/
lemma isDilatation_def (δ : Collineation P L) :
    IsDilatation δ = ∀ l : L, Parallel P (δ.lineEquiv l) l := rfl

/-- Explicit characterization of `IsDilatation`. -/
@[simp, grind =] lemma isDilatation_iff {δ : Collineation P L} :
    IsDilatation δ ↔ ∀ l : L, Parallel P (δ.lineEquiv l) l := Iff.rfl

/-- The identity collineation is a dilatation. -/
lemma isDilatation_one : IsDilatation (1 : Collineation P L) :=
  fun _ ↦ Parallel.refl _

/-- The inverse of a dilatation is a dilatation. -/
lemma IsDilatation.inv {δ : Collineation P L} (h : IsDilatation δ) : IsDilatation δ⁻¹ := by
  intro l
  have hp : Parallel P (δ.lineEquiv (δ⁻¹.lineEquiv l)) (δ⁻¹.lineEquiv l) := h (δ⁻¹.lineEquiv l)
  have heq : δ.lineEquiv (δ⁻¹.lineEquiv l) = l := δ.lineEquiv.apply_symm_apply l
  rw [heq] at hp
  exact hp.symm

/-- Conjugating a dilatation by any collineation yields a dilatation. -/
lemma IsDilatation.conj {δ : Collineation P L} (h : IsDilatation δ)
    (g : Collineation P L) : IsDilatation (g * δ * g⁻¹) := by
  intro l
  have hp : Parallel P (g.lineEquiv (δ.lineEquiv (g⁻¹.lineEquiv l)))
      (g.lineEquiv (g⁻¹.lineEquiv l)) :=
    g.toIso.parallel_iff.mpr (h (g⁻¹.lineEquiv l))
  simpa [Collineation.mul_lineEquiv, Collineation.inv_lineEquiv] using hp

/-- A *translation* of an affine plane `(P, L)` is either the identity collineation or a
fixed-point-free dilatation. -/
def IsTranslation (φ : Collineation P L) : Prop :=
  IsDilatation φ ∧ (φ = 1 ∨ ∀ p : P, φ.pointEquiv p ≠ p)

/-- Definitional unfolding of `IsTranslation`. -/
lemma isTranslation_def (φ : Collineation P L) :
    IsTranslation φ = (IsDilatation φ ∧ (φ = 1 ∨ ∀ p : P, φ.pointEquiv p ≠ p)) := rfl

/-- Explicit characterization of `IsTranslation`. -/
@[simp, grind =] lemma isTranslation_iff {φ : Collineation P L} :
    IsTranslation φ ↔ IsDilatation φ ∧ (φ = 1 ∨ ∀ p : P, φ.pointEquiv p ≠ p) := Iff.rfl

/-- Every translation is a dilatation. -/
lemma IsTranslation.isDilatation {φ : Collineation P L} (h : IsTranslation φ) :
    IsDilatation φ := h.1

/-- The identity collineation is a translation. -/
lemma isTranslation_one : IsTranslation (1 : Collineation P L) :=
  ⟨isDilatation_one, Or.inl rfl⟩

/-- The inverse of a translation is a translation. -/
lemma IsTranslation.inv {φ : Collineation P L} (h : IsTranslation φ) : IsTranslation φ⁻¹ := by
  refine ⟨h.1.inv, ?_⟩
  rcases h.2 with rfl | hfp
  · exact Or.inl inv_one
  · refine Or.inr fun p hp ↦ hfp p ?_
    have := congrArg φ.pointEquiv hp
    simpa [Collineation.inv_pointEquiv] using this.symm

/-- Conjugating a translation by any collineation yields a translation. -/
lemma IsTranslation.conj {φ : Collineation P L} (h : IsTranslation φ)
    (g : Collineation P L) : IsTranslation (g * φ * g⁻¹) := by
  refine ⟨h.1.conj g, ?_⟩
  rcases h.2 with rfl | hfp
  · exact Or.inl (by simp)
  · refine Or.inr fun p hp ↦ hfp (g⁻¹.pointEquiv p) ?_
    have := congrArg g⁻¹.pointEquiv hp
    simpa [Collineation.mul_pointEquiv, Collineation.inv_pointEquiv] using this

/-- The translation subgroup is normal in the dilatation subgroup. -/
theorem translationSubgroup_normal_in_dilatation
    {δ φ : Collineation P L} (hφ : IsTranslation φ) :
    IsTranslation (δ * φ * δ⁻¹) :=
  hφ.conj δ

end DilatationsAndTranslationsDefs

section DilatationGroups

variable {P L : Type*} [Membership P L] [AffinePlane P L]

/-- A collineation `δ` is a dilatation iff for every pair of distinct points `p ≠ q`, the image
line `δ(pq)` is parallel to `pq`. -/
theorem isDilatation_iff_forall_ne {δ : Collineation P L} :
    IsDilatation δ ↔ ∀ {p q : P} (h : p ≠ q),
      Parallel P (δ.lineEquiv (joinLine L h)) (joinLine L h) := by
  refine ⟨fun h p q hpq ↦ h (joinLine L hpq), fun h l ↦ ?_⟩
  obtain ⟨p, q, hpq, hpl, hql⟩ := AffinePlane.exists_pair_mem_line (P := P) l
  have hl : joinLine L hpq = l := eq_joinLine_of_mem hpq hpl hql
  rw [← hl]
  exact h hpq

/-- A collineation sends `joinLine L h` to `joinLine L (δ.pointEquiv.injective.ne h)`. -/
lemma Collineation.lineEquiv_joinLine (δ : Collineation P L) {p q : P} (h : p ≠ q) :
    δ.lineEquiv (joinLine L h) = joinLine L (δ.pointEquiv.injective.ne h) :=
  joinLine_unique (δ.pointEquiv.injective.ne h)
    (δ.mem_iff.mpr (left_mem_joinLine h)) (δ.mem_iff.mpr (right_mem_joinLine h))

/-- A collineation maps `parallelLineThrough p l` to
`parallelLineThrough (δ.pointEquiv p) (δ.lineEquiv l)`. -/
lemma Collineation.lineEquiv_parallelLineThrough (δ : Collineation P L) (p : P) (l : L) :
    δ.lineEquiv (parallelLineThrough p l) =
      parallelLineThrough (δ.pointEquiv p) (δ.lineEquiv l) :=
  parallelLineThrough_unique (δ.mem_iff.mpr (mem_parallelLineThrough p l))
    ((δ.toIso.parallel_iff).mpr (parallel_parallelLineThrough p l).symm)

/-- A collineation maps `interLine hnp` to the intersection of the image lines. -/
lemma Collineation.pointEquiv_interLine (δ : Collineation P L) {l₁ l₂ : L}
    (hnp : ¬ Parallel P l₁ l₂) :
    δ.pointEquiv (interLine hnp) =
      interLine (mt (δ.toIso.parallel_iff).mp hnp) :=
  interLine_unique _
    (δ.mem_iff.mpr (interLine_mem_left hnp)) (δ.mem_iff.mpr (interLine_mem_right hnp))

/-- The product (composition) of two dilatations is a dilatation. -/
lemma IsDilatation.mul {δ₁ δ₂ : Collineation P L}
    (h₁ : IsDilatation δ₁) (h₂ : IsDilatation δ₂) : IsDilatation (δ₁ * δ₂) :=
  fun l ↦ (δ₁.toIso.parallel_iff.mpr (h₂ l)).trans (h₁ l)

/-- If a dilatation fixes `p`, it fixes every line through `p`. -/
lemma IsDilatation.lineEquiv_joinLine_eq_of_fix_left {δ : Collineation P L} (hδ : IsDilatation δ)
    {p q : P} (hpq : p ≠ q) (hp : δ.pointEquiv p = p) :
    δ.lineEquiv (joinLine L hpq) = joinLine L hpq := by
  have hm : p ∈ δ.lineEquiv (joinLine L hpq) := by
    have h0 : δ.pointEquiv p ∈ δ.lineEquiv (joinLine L hpq) :=
      δ.mem_iff.mpr (left_mem_joinLine hpq)
    rwa [hp] at h0
  exact (hδ (joinLine L hpq)).eq_of_mem hm (left_mem_joinLine hpq)

/-- If a dilatation fixes `q`, it fixes every line through `q`. -/
lemma IsDilatation.lineEquiv_joinLine_eq_of_fix_right {δ : Collineation P L} (hδ : IsDilatation δ)
    {p q : P} (hpq : p ≠ q) (hq : δ.pointEquiv q = q) :
    δ.lineEquiv (joinLine L hpq) = joinLine L hpq := by
  have hm : q ∈ δ.lineEquiv (joinLine L hpq) := by
    have h0 : δ.pointEquiv q ∈ δ.lineEquiv (joinLine L hpq) :=
      δ.mem_iff.mpr (right_mem_joinLine hpq)
    rwa [hq] at h0
  exact (hδ (joinLine L hpq)).eq_of_mem hm (right_mem_joinLine hpq)

/-- If a dilatation fixes two distinct points, it fixes every point on their joining line. -/
lemma IsDilatation.fix_of_mem_joinLine {δ : Collineation P L} (hδ : IsDilatation δ)
    {p q x : P} (hpq : p ≠ q) (hp : δ.pointEquiv p = p) (hq : δ.pointEquiv q = q)
    (hx : x ∈ joinLine L hpq) : δ.pointEquiv x = x := by
  by_cases hxp : x = p; · exact hxp ▸ hp
  by_cases hxq : x = q; · exact hxq ▸ hq
  obtain ⟨r, hr⟩ := exists_point_not_mem (joinLine L hpq)
  have hrp : r ≠ p := fun e ↦ hr (e ▸ left_mem_joinLine (L := L) hpq)
  have hrq : r ≠ q := fun e ↦ hr (e ▸ right_mem_joinLine (L := L) hpq)
  have hrx : r ≠ x := fun e ↦ hr (e ▸ hx)
  have hpr_fix := hδ.lineEquiv_joinLine_eq_of_fix_right hrp hp
  have hqr_fix := hδ.lineEquiv_joinLine_eq_of_fix_right hrq hq
  have hnp_pq_r : ¬ Parallel P (joinLine L hrp) (joinLine L hrq) := fun hpar ↦ by
    have heq := hpar.eq_of_mem (left_mem_joinLine hrp) (left_mem_joinLine hrq)
    exact hr (eq_joinLine_of_mem hpq (right_mem_joinLine hrp)
      (heq ▸ right_mem_joinLine hrq) ▸ left_mem_joinLine hrp)
  have hne_pr_qr : joinLine L hrp ≠ joinLine L hrq := fun e ↦ hnp_pq_r (e ▸ Parallel.refl _)
  have hr_fix : δ.pointEquiv r = r :=
    PartialLinear.eq_of_ne_line hne_pr_qr
      (hpr_fix ▸ δ.mem_iff.mpr (left_mem_joinLine hrp)) (left_mem_joinLine hrp)
      (hqr_fix ▸ δ.mem_iff.mpr (left_mem_joinLine hrq)) (left_mem_joinLine hrq)
  have hxr_fix := hδ.lineEquiv_joinLine_eq_of_fix_left hrx hr_fix
  have hpq_fix := hδ.lineEquiv_joinLine_eq_of_fix_left hpq hp
  have hnp_x : ¬ Parallel P (joinLine L hpq) (joinLine L hrx) := fun hpar ↦
    hr (hpar.eq_of_mem hx (right_mem_joinLine hrx) ▸ left_mem_joinLine hrx)
  have hne_pq_xr : joinLine L hpq ≠ joinLine L hrx := fun e ↦ hnp_x (e ▸ Parallel.refl _)
  exact PartialLinear.eq_of_ne_line hne_pq_xr
    (hpq_fix ▸ δ.mem_iff.mpr hx) hx
    (hxr_fix ▸ δ.mem_iff.mpr (right_mem_joinLine hrx)) (right_mem_joinLine hrx)

/-- If a dilatation fixes two distinct points `p ≠ q`, it is the identity collineation. -/
theorem IsDilatation.eq_one_of_fix_two {δ : Collineation P L} (hδ : IsDilatation δ)
    {p q : P} (hpq : p ≠ q) (hp : δ.pointEquiv p = p) (hq : δ.pointEquiv q = q) :
    δ = 1 := by
  have hpt : ∀ x : P, δ.pointEquiv x = x := fun x ↦ by
    by_cases hx : x ∈ joinLine L hpq
    · exact hδ.fix_of_mem_joinLine hpq hp hq hx
    · have hxp : x ≠ p := fun e ↦ hx (e ▸ left_mem_joinLine (L := L) hpq)
      have hxq : x ≠ q := fun e ↦ hx (e ▸ right_mem_joinLine (L := L) hpq)
      have hpx_fix := hδ.lineEquiv_joinLine_eq_of_fix_right hxp hp
      have hqx_fix := hδ.lineEquiv_joinLine_eq_of_fix_right hxq hq
      have hnp : ¬ Parallel P (joinLine L hxp) (joinLine L hxq) := fun hpar ↦
        hx (eq_joinLine_of_mem hpq (right_mem_joinLine hxp)
          (hpar.eq_of_mem (left_mem_joinLine hxp) (left_mem_joinLine hxq) ▸
            right_mem_joinLine hxq) ▸ left_mem_joinLine hxp)
      have hne_px_qx : joinLine L hxp ≠ joinLine L hxq := fun e ↦ hnp (e ▸ Parallel.refl _)
      exact PartialLinear.eq_of_ne_line hne_px_qx
        (hpx_fix ▸ δ.mem_iff.mpr (left_mem_joinLine hxp)) (left_mem_joinLine hxp)
        (hqx_fix ▸ δ.mem_iff.mpr (left_mem_joinLine hxq)) (left_mem_joinLine hxq)
  ext x
  · exact hpt x
  · obtain ⟨a, b, hab, ha, hb⟩ := AffinePlane.exists_pair_mem_line (P := P) x
    have ha' : a ∈ δ.lineEquiv x := by
      have hm := δ.mem_iff.mpr ha
      rwa [hpt a] at hm
    have hb' : b ∈ δ.lineEquiv x := by
      have hm := δ.mem_iff.mpr hb
      rwa [hpt b] at hm
    exact PartialLinear.eq_of_ne_point hab ha' hb' ha hb

/-- Every non-identity translation has a uniform trace direction: for any `p, q`, the trace
lines `joinLine L hp` and `joinLine L hq` are parallel. -/
theorem IsTranslation.parallel_trace {φ : Collineation P L} (hφ : IsTranslation φ)
    (hne : φ ≠ 1) (p q : P) :
    Parallel P (joinLine L ((hφ.2.resolve_left hne) p))
      (joinLine L ((hφ.2.resolve_left hne) q)) := by
  have hp : φ.pointEquiv p ≠ p := (hφ.2.resolve_left hne) p
  have hq : φ.pointEquiv q ≠ q := (hφ.2.resolve_left hne) q
  by_cases hq_mem : q ∈ joinLine L hp
  · have hφp_mem : φ.pointEquiv p ∈ joinLine L hp := left_mem_joinLine hp
    have hfix_line : φ.lineEquiv (joinLine L hp) = joinLine L hp :=
      (hφ.1 (joinLine L hp)).eq_of_mem (φ.mem_iff.mpr (right_mem_joinLine hp)) hφp_mem
    have hφq_mem : φ.pointEquiv q ∈ joinLine L hp := hfix_line ▸ φ.mem_iff.mpr hq_mem
    rw [eq_joinLine_of_mem hq hφq_mem hq_mem]
  · refine Or.inr fun z ⟨hzp, hzq⟩ ↦ (hφ.2.resolve_left hne) z ?_
    have hlp_fix : φ.lineEquiv (joinLine L hp) = joinLine L hp :=
      (hφ.1 (joinLine L hp)).eq_of_mem
        (φ.mem_iff.mpr (right_mem_joinLine hp)) (left_mem_joinLine hp)
    have hlq_fix : φ.lineEquiv (joinLine L hq) = joinLine L hq :=
      (hφ.1 (joinLine L hq)).eq_of_mem
        (φ.mem_iff.mpr (right_mem_joinLine hq)) (left_mem_joinLine hq)
    have hne_lines : joinLine L hp ≠ joinLine L hq :=
      fun e ↦ hq_mem (e ▸ right_mem_joinLine hq)
    exact PartialLinear.eq_of_ne_line hne_lines
      (hlp_fix ▸ φ.mem_iff.mpr hzp) hzp (hlq_fix ▸ φ.mem_iff.mpr hzq) hzq

/-- **Uniqueness of translations**: two translations agreeing at a single point `p` are equal. -/
theorem IsTranslation.eq_of_apply_eq {φ₁ φ₂ : Collineation P L}
    (h₁ : IsTranslation φ₁) (h₂ : IsTranslation φ₂) {p : P}
    (heq : φ₁.pointEquiv p = φ₂.pointEquiv p) : φ₁ = φ₂ := by
  by_cases h1_one : φ₁ = 1
  · subst h1_one
    rcases h₂.2 with rfl | hfp₂
    · rfl
    · exact False.elim (hfp₂ p heq.symm)
  by_cases h2_one : φ₂ = 1
  · subst h2_one
    rcases h₁.2 with rfl | hfp₁
    · rfl
    · exact False.elim (hfp₁ p heq)
  have hp₁ : φ₁.pointEquiv p ≠ p := (h₁.2.resolve_left h1_one) p
  have hp₂ : φ₂.pointEquiv p ≠ p := (h₂.2.resolve_left h2_one) p
  have hsame : ∀ x : P, x ∉ joinLine L hp₁ → φ₁.pointEquiv x = φ₂.pointEquiv x := by
    intro x hx
    have hxp : x ≠ p := fun e ↦ hx (e ▸ right_mem_joinLine (L := L) hp₁)
    have hx₁ : φ₁.pointEquiv x ≠ x := (h₁.2.resolve_left h1_one) x
    have hx₂ : φ₂.pointEquiv x ≠ x := (h₂.2.resolve_left h2_one) x
    have hpar_tr : Parallel P (joinLine L hx₁) (joinLine L hx₂) := by
      have h1 := h₁.parallel_trace h1_one x p
      have h2 := h₂.parallel_trace h2_one x p
      have hl : joinLine L hp₁ = joinLine L hp₂ := by simp only [heq]
      exact h1.trans (hl ▸ h2.symm)
    have hmem_tr : φ₁.pointEquiv x ∈ joinLine L hx₂ := by
      have heq_tr := hpar_tr.eq_of_mem (right_mem_joinLine hx₁) (right_mem_joinLine hx₂)
      exact heq_tr ▸ left_mem_joinLine hx₁
    have hpar_side :
        Parallel P (φ₁.lineEquiv (joinLine L hxp)) (φ₂.lineEquiv (joinLine L hxp)) :=
      (h₁.1 (joinLine L hxp)).trans (h₂.1 (joinLine L hxp)).symm
    have hmem_side : φ₁.pointEquiv x ∈ φ₂.lineEquiv (joinLine L hxp) := by
      have heq_s := hpar_side.eq_of_mem
        (heq ▸ φ₁.mem_iff.mpr (right_mem_joinLine hxp)) (φ₂.mem_iff.mpr (right_mem_joinLine hxp))
      exact heq_s ▸ φ₁.mem_iff.mpr (left_mem_joinLine hxp)
    have hnp : ¬ Parallel P (joinLine L hx₂) (φ₂.lineEquiv (joinLine L hxp)) := by
      intro hpar
      have hp_trace : Parallel P (joinLine L hp₂) (joinLine L hxp) :=
        (h₂.parallel_trace h2_one p x).trans (hpar.trans (h₂.1 (joinLine L hxp)))
      have heq_l : joinLine L hp₂ = joinLine L hxp :=
        hp_trace.eq_of_mem (right_mem_joinLine hp₂) (right_mem_joinLine hxp)
      have hl12 : joinLine L hp₁ = joinLine L hp₂ := by simp only [heq]
      exact hx (hl12 ▸ heq_l ▸ left_mem_joinLine hxp)
    have hne_l₀ : joinLine L hx₂ ≠ φ₂.lineEquiv (joinLine L hxp) :=
      fun e ↦ hnp (e ▸ Parallel.refl _)
    exact PartialLinear.eq_of_ne_line hne_l₀
      hmem_tr (left_mem_joinLine hx₂) hmem_side (φ₂.mem_iff.mpr (left_mem_joinLine hxp))
  obtain ⟨y, hy⟩ := exists_point_not_mem (joinLine L hp₁)
  have hy_eq : φ₁.pointEquiv y = φ₂.pointEquiv y := hsame y hy
  have hy₁ : φ₁.pointEquiv y ≠ y := (h₁.2.resolve_left h1_one) y
  have hy₂ : φ₂.pointEquiv y ≠ y := (h₂.2.resolve_left h2_one) y
  have hnot_on_y : ∀ x : P, x ∈ joinLine L hp₁ → x ∉ joinLine L hy₁ := by
    intro x hx hxy
    have heq_l : joinLine L hp₁ = joinLine L hy₁ :=
      (h₁.parallel_trace h1_one p y).eq_of_mem hx hxy
    exact hy (heq_l ▸ right_mem_joinLine hy₁)
  have hpt : ∀ x : P, φ₁.pointEquiv x = φ₂.pointEquiv x := fun x ↦ by
    by_cases hx : x ∈ joinLine L hp₁
    · have hxy : x ∉ joinLine L hy₁ := hnot_on_y x hx
      have hxy' : x ∉ joinLine L hy₂ := by
        have hl : joinLine L hy₁ = joinLine L hy₂ := by simp only [hy_eq]
        exact hl ▸ hxy
      have hxp : x ≠ y := fun e ↦ hy (e ▸ hx)
      have hx₁ : φ₁.pointEquiv x ≠ x := (h₁.2.resolve_left h1_one) x
      have hx₂ : φ₂.pointEquiv x ≠ x := (h₂.2.resolve_left h2_one) x
      have hpar_tr : Parallel P (joinLine L hx₁) (joinLine L hx₂) := by
        have h1 := h₁.parallel_trace h1_one x y
        have h2 := h₂.parallel_trace h2_one x y
        have hl : joinLine L hy₁ = joinLine L hy₂ := by simp only [hy_eq]
        exact h1.trans (hl ▸ h2.symm)
      have hmem_tr : φ₁.pointEquiv x ∈ joinLine L hx₂ := by
        have heq_tr := hpar_tr.eq_of_mem (right_mem_joinLine hx₁) (right_mem_joinLine hx₂)
        exact heq_tr ▸ left_mem_joinLine hx₁
      have hpar_side :
          Parallel P (φ₁.lineEquiv (joinLine L hxp)) (φ₂.lineEquiv (joinLine L hxp)) :=
        (h₁.1 (joinLine L hxp)).trans (h₂.1 (joinLine L hxp)).symm
      have hmem_side : φ₁.pointEquiv x ∈ φ₂.lineEquiv (joinLine L hxp) := by
        have heq_s := hpar_side.eq_of_mem
          (hy_eq ▸ φ₁.mem_iff.mpr (right_mem_joinLine hxp))
          (φ₂.mem_iff.mpr (right_mem_joinLine hxp))
        exact heq_s ▸ φ₁.mem_iff.mpr (left_mem_joinLine hxp)
      have hnp : ¬ Parallel P (joinLine L hx₂) (φ₂.lineEquiv (joinLine L hxp)) := by
        intro hpar
        have hy_trace : Parallel P (joinLine L hy₂) (joinLine L hxp) :=
          (h₂.parallel_trace h2_one y x).trans (hpar.trans (h₂.1 (joinLine L hxp)))
        have heq_l : joinLine L hy₂ = joinLine L hxp :=
          hy_trace.eq_of_mem (right_mem_joinLine hy₂) (right_mem_joinLine hxp)
        exact hxy' (heq_l ▸ left_mem_joinLine hxp)
      have hne_l : joinLine L hx₂ ≠ φ₂.lineEquiv (joinLine L hxp) :=
        fun e ↦ hnp (e ▸ Parallel.refl _)
      exact PartialLinear.eq_of_ne_line hne_l
        hmem_tr (left_mem_joinLine hx₂) hmem_side (φ₂.mem_iff.mpr (left_mem_joinLine hxp))
    · exact hsame x hx
  ext x
  · exact hpt x
  · obtain ⟨a, b, hab, ha, hb⟩ := AffinePlane.exists_pair_mem_line (P := P) x
    have ha₁ : φ₂.pointEquiv a ∈ φ₁.lineEquiv x := hpt a ▸ φ₁.mem_iff.mpr ha
    have hb₁ : φ₂.pointEquiv b ∈ φ₁.lineEquiv x := hpt b ▸ φ₁.mem_iff.mpr hb
    exact PartialLinear.eq_of_ne_point (φ₂.pointEquiv.injective.ne hab)
      ha₁ hb₁ (φ₂.mem_iff.mpr ha) (φ₂.mem_iff.mpr hb)

/-- The product of two translations is a translation. -/
theorem IsTranslation.mul {φ₁ φ₂ : Collineation P L}
    (h₁ : IsTranslation φ₁) (h₂ : IsTranslation φ₂) : IsTranslation (φ₁ * φ₂) := by
  refine ⟨h₁.1.mul h₂.1, ?_⟩
  by_cases h : φ₁ * φ₂ = 1
  · exact Or.inl h
  · refine Or.inr fun p hp ↦ h ?_
    have hp' : φ₁.pointEquiv (φ₂.pointEquiv p) = p := hp
    rcases h₂.2 with rfl | _
    · rw [mul_one] at h ⊢
      exact False.elim ((h₁.2.resolve_left h) p hp')
    · have hinv : φ₁ = φ₂⁻¹ := h₁.eq_of_apply_eq h₂.inv (p := φ₂.pointEquiv p) (by
        simp [hp'])
      rw [hinv, inv_mul_cancel]

end DilatationGroups

/-- The subgroup of all dilatations of an affine plane `(P, L)`. -/
def dilatationSubgroup (P L : Type*) [Membership P L] [AffinePlane P L] :
    Subgroup (Collineation P L) where
  carrier := {δ | IsDilatation δ}
  one_mem' := isDilatation_one
  mul_mem' := IsDilatation.mul
  inv_mem' := IsDilatation.inv

/-- Membership in `dilatationSubgroup P L` is equivalent to `IsDilatation`. -/
@[simp, grind =] lemma mem_dilatationSubgroup_iff {P L : Type*} [Membership P L]
    [AffinePlane P L] {δ : Collineation P L} :
    δ ∈ dilatationSubgroup P L ↔ IsDilatation δ := Iff.rfl

/-- The subgroup of all translations of an affine plane `(P, L)`. -/
def translationSubgroup (P L : Type*) [Membership P L] [AffinePlane P L] :
    Subgroup (Collineation P L) where
  carrier := {φ | IsTranslation φ}
  one_mem' := isTranslation_one
  mul_mem' := IsTranslation.mul
  inv_mem' := IsTranslation.inv

/-- Membership in `translationSubgroup P L` is equivalent to `IsTranslation`. -/
@[simp, grind =] lemma mem_translationSubgroup_iff {P L : Type*} [Membership P L]
    [AffinePlane P L] {φ : Collineation P L} :
    φ ∈ translationSubgroup P L ↔ IsTranslation φ := Iff.rfl

/-- Every translation belongs to the dilatation subgroup. -/
theorem translationSubgroup_le_dilatationSubgroup {P L : Type*} [Membership P L]
    [AffinePlane P L] :
    translationSubgroup P L ≤ dilatationSubgroup P L :=
  fun _ h ↦ h.isDilatation

end Papers.arxiv_2209_02636

end
