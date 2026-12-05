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

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.Configuration.Tactical
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic

/-!
# Desarguesian Affine Planes, Dilatations, and Translations

Formalization of Sections 1.1 and 1.2 of Zaka and Peters (arXiv:2211.16055v2) on combinatorial
affine planes `(P, L)` (`Configuration.AffinePlane P L`), under standard Lean axioms:

- **Desargues' Axiom (`IsDesarguesian`)**: Both parallel perspective (Fig. 1(a)) and central
  perspective (Fig. 1(b)) configurations for Desarguesian triangles (`AreDesarguesianTriangles`).
- **Dilatations and Translations (`IsDilatation`, `IsTranslation`)**: Subgroups
  `dilatationSubgroup` and `translationSubgroup` of `Configuration.Collineation P L`, rigidity of
  dilatations fixing two distinct points (`IsDilatation.eq_one_of_two_fixed`), trace parallelism
  of nontrivial translations (`IsTranslation.parallel_trace`), and normality of the translation
  subgroup in the dilatation group (`translationSubgroup_normal`).
- **Coordinate Affine Planes over Division Rings (`LeftAffineLine K`)**: Full verification that
  `(K × K, LeftAffineLine K)` is a Desarguesian affine plane over any `DivisionRing K`,
  instantiated on the non-commutative skew field `Quaternion ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2211_16055

open Configuration

section JoiningLines

/-- Unique joining line through two distinct points `p ≠ q` in an affine plane. -/
noncomputable def lineThrough {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} (hne : p ≠ q) : L :=
  (AffinePlane.existsUnique_line hne).choose

/-- Definitional unfolding of `lineThrough`. -/
lemma lineThrough_def {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} (hne : p ≠ q) :
    lineThrough (L := L) hne = (AffinePlane.existsUnique_line hne).choose := rfl

/-- The first endpoint lies on `lineThrough hne`. -/
@[simp] lemma mem_lineThrough_left {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} (hne : p ≠ q) : p ∈ lineThrough (L := L) hne :=
  (AffinePlane.existsUnique_line hne).choose_spec.1.1

/-- The second endpoint lies on `lineThrough hne`. -/
@[simp] lemma mem_lineThrough_right {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} (hne : p ≠ q) : q ∈ lineThrough (L := L) hne :=
  (AffinePlane.existsUnique_line hne).choose_spec.1.2

/-- Characterization of equality with `lineThrough hne`. -/
lemma eq_lineThrough_iff {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} (hne : p ≠ q) {l : L} :
    l = lineThrough hne ↔ p ∈ l ∧ q ∈ l :=
  ⟨by rintro rfl; exact ⟨mem_lineThrough_left hne, mem_lineThrough_right hne⟩,
   fun hl ↦ (AffinePlane.existsUnique_line hne).choose_spec.2 l hl⟩

/-- Symmetry of the joining line `lineThrough`. -/
lemma lineThrough_symm {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} (hne : p ≠ q) : lineThrough (L := L) hne.symm = lineThrough hne :=
  (eq_lineThrough_iff hne).mpr ⟨mem_lineThrough_right hne.symm, mem_lineThrough_left hne.symm⟩

/-- A line containing two distinct points `p ≠ q` equals `lineThrough hne`. -/
lemma lineThrough_eq_of_mem {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} {l : L} (hne : p ≠ q) (hp : p ∈ l) (hq : q ∈ l) :
    lineThrough hne = l :=
  ((eq_lineThrough_iff hne).mpr ⟨hp, hq⟩).symm

/-- If `q ∉ l` and `p ∈ l`, then `lineThrough hpq ≠ l`. -/
lemma lineThrough_ne_of_not_mem {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} {l : L} (hpq : p ≠ q) (hq : q ∉ l) :
    lineThrough hpq ≠ l :=
  fun h ↦ hq (h ▸ mem_lineThrough_right hpq)

/-- If `p ∈ l` and `q ∉ l`, then `lineThrough hpq` is not parallel to `l`. -/
lemma not_parallel_lineThrough_of_not_mem {P L : Type*} [Membership P L] [AffinePlane P L]
    {p q : P} {l : L} (hpq : p ≠ q)
    (hp : p ∈ l) (hq : q ∉ l) : ¬ Parallel P (lineThrough hpq) l :=
  fun hpar ↦ hq ((hpar.eq_of_mem (mem_lineThrough_left hpq) hp) ▸ mem_lineThrough_right hpq)

end JoiningLines

section DesarguesAxiom

/-- Configuration predicate stating that triangles `(A, B, C)` and `(A', B', C')` are
Desarguesian (in parallel or central perspective with two pairs of parallel sides). -/
def AreDesarguesianTriangles {P L : Type*} [Membership P L]
    (A B C A' B' C' : P) (lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L) : Prop :=
  lAA' ≠ lBB' ∧ lBB' ≠ lCC' ∧ lAA' ≠ lCC' ∧
  A ∈ lAA' ∧ A' ∈ lAA' ∧
  B ∈ lBB' ∧ B' ∈ lBB' ∧
  C ∈ lCC' ∧ C' ∈ lCC' ∧
  A ≠ B ∧ B ≠ C ∧ A ≠ C ∧
  A' ≠ B' ∧ B' ≠ C' ∧ A' ≠ C' ∧
  A ∈ lAB ∧ B ∈ lAB ∧
  A' ∈ lA'B' ∧ B' ∈ lA'B' ∧
  B ∈ lBC ∧ C ∈ lBC ∧
  B' ∈ lB'C' ∧ C' ∈ lB'C' ∧
  A ∈ lAC ∧ C ∈ lAC ∧
  A' ∈ lA'C' ∧ C' ∈ lA'C' ∧
  lAB ≠ lA'B' ∧ lBC ≠ lB'C' ∧
  ((Parallel P lAA' lBB' ∧ Parallel P lBB' lCC') ∨
    (∃ O₀ : P, O₀ ∈ lAA' ∧ O₀ ∈ lBB' ∧ O₀ ∈ lCC')) ∧
  Parallel P lAB lA'B' ∧ Parallel P lBC lB'C'

/-- Definitional unfolding of `AreDesarguesianTriangles`. -/
lemma areDesarguesianTriangles_def {P L : Type*} [Membership P L]
    (A B C A' B' C' : P) (lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L) :
    AreDesarguesianTriangles A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' =
      (lAA' ≠ lBB' ∧ lBB' ≠ lCC' ∧ lAA' ≠ lCC' ∧
       A ∈ lAA' ∧ A' ∈ lAA' ∧ B ∈ lBB' ∧ B' ∈ lBB' ∧ C ∈ lCC' ∧ C' ∈ lCC' ∧
       A ≠ B ∧ B ≠ C ∧ A ≠ C ∧ A' ≠ B' ∧ B' ≠ C' ∧ A' ≠ C' ∧
       A ∈ lAB ∧ B ∈ lAB ∧ A' ∈ lA'B' ∧ B' ∈ lA'B' ∧
       B ∈ lBC ∧ C ∈ lBC ∧ B' ∈ lB'C' ∧ C' ∈ lB'C' ∧
       A ∈ lAC ∧ C ∈ lAC ∧ A' ∈ lA'C' ∧ C' ∈ lA'C' ∧
       lAB ≠ lA'B' ∧ lBC ≠ lB'C' ∧
       ((Parallel P lAA' lBB' ∧ Parallel P lBB' lCC') ∨
         (∃ O₀ : P, O₀ ∈ lAA' ∧ O₀ ∈ lBB' ∧ O₀ ∈ lCC')) ∧
       Parallel P lAB lA'B' ∧ Parallel P lBC lB'C') := rfl

/-- A *Desarguesian affine plane* is an affine plane `(P, L)` satisfying Desargues' Axiom for both
parallel perspective lines (Fig. 1(a)) and concurrent perspective lines (Fig. 1(b)). -/
class IsDesarguesian (P L : Type*) [Membership P L] [AffinePlane P L] : Prop where
  /-- Desargues' Axiom: for any Desarguesian pair of triangles `(A, B, C)` and `(A', B', C')`,
  the third pair of corresponding sides `lAC` and `lA'C'` are parallel. -/
  desargues : ∀ {A B C A' B' C' : P}
    {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L},
    AreDesarguesianTriangles A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' →
    Parallel P lAC lA'C'

/-- Definitional characterization of `IsDesarguesian`. -/
lemma isDesarguesian_iff (P L : Type*) [Membership P L] [AffinePlane P L] :
    IsDesarguesian P L ↔ ∀ {A B C A' B' C' : P}
      {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L},
      AreDesarguesianTriangles A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' →
      Parallel P lAC lA'C' :=
  ⟨fun h ↦ h.desargues, fun h ↦ ⟨h⟩⟩

section DesarguesAPI

variable {P L : Type*} [Membership P L] [AffinePlane P L] [IsDesarguesian P L]

/-- Parallel-perspective specialization of Desargues' Axiom (Fig. 1(a)). -/
theorem IsDesarguesian.desargues_of_parallel {A B C A' B' C' : P}
    {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L}
    (h12 : lAA' ≠ lBB') (h23 : lBB' ≠ lCC') (h13 : lAA' ≠ lCC')
    (hAA' : A ∈ lAA' ∧ A' ∈ lAA') (hBB' : B ∈ lBB' ∧ B' ∈ lBB') (hCC' : C ∈ lCC' ∧ C' ∈ lCC')
    (hABC : A ≠ B ∧ B ≠ C ∧ A ≠ C) (hA'B'C' : A' ≠ B' ∧ B' ≠ C' ∧ A' ≠ C')
    (hAB : A ∈ lAB ∧ B ∈ lAB) (hA'B' : A' ∈ lA'B' ∧ B' ∈ lA'B')
    (hBC : B ∈ lBC ∧ C ∈ lBC) (hB'C' : B' ∈ lB'C' ∧ C' ∈ lB'C')
    (hAC : A ∈ lAC ∧ C ∈ lAC) (hA'C' : A' ∈ lA'C' ∧ C' ∈ lA'C')
    (hneAB : lAB ≠ lA'B') (hneBC : lBC ≠ lB'C')
    (hparPersp : Parallel P lAA' lBB' ∧ Parallel P lBB' lCC')
    (hparAB : Parallel P lAB lA'B') (hparBC : Parallel P lBC lB'C') :
    Parallel P lAC lA'C' :=
  IsDesarguesian.desargues
    ⟨h12, h23, h13, hAA'.1, hAA'.2, hBB'.1, hBB'.2, hCC'.1, hCC'.2,
     hABC.1, hABC.2.1, hABC.2.2, hA'B'C'.1, hA'B'C'.2.1, hA'B'C'.2.2,
     hAB.1, hAB.2, hA'B'.1, hA'B'.2, hBC.1, hBC.2, hB'C'.1, hB'C'.2,
     hAC.1, hAC.2, hA'C'.1, hA'C'.2, hneAB, hneBC, Or.inl hparPersp, hparAB, hparBC⟩

/-- Central-perspective specialization of Desargues' Axiom (Fig. 1(b)). -/
theorem IsDesarguesian.desargues_of_concurrent {A B C A' B' C' O₀ : P}
    {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L}
    (h12 : lAA' ≠ lBB') (h23 : lBB' ≠ lCC') (h13 : lAA' ≠ lCC')
    (hAA' : A ∈ lAA' ∧ A' ∈ lAA') (hBB' : B ∈ lBB' ∧ B' ∈ lBB') (hCC' : C ∈ lCC' ∧ C' ∈ lCC')
    (hABC : A ≠ B ∧ B ≠ C ∧ A ≠ C) (hA'B'C' : A' ≠ B' ∧ B' ≠ C' ∧ A' ≠ C')
    (hAB : A ∈ lAB ∧ B ∈ lAB) (hA'B' : A' ∈ lA'B' ∧ B' ∈ lA'B')
    (hBC : B ∈ lBC ∧ C ∈ lBC) (hB'C' : B' ∈ lB'C' ∧ C' ∈ lB'C')
    (hAC : A ∈ lAC ∧ C ∈ lAC) (hA'C' : A' ∈ lA'C' ∧ C' ∈ lA'C')
    (hneAB : lAB ≠ lA'B') (hneBC : lBC ≠ lB'C')
    (hconc : O₀ ∈ lAA' ∧ O₀ ∈ lBB' ∧ O₀ ∈ lCC')
    (hparAB : Parallel P lAB lA'B') (hparBC : Parallel P lBC lB'C') :
    Parallel P lAC lA'C' :=
  IsDesarguesian.desargues
    ⟨h12, h23, h13, hAA'.1, hAA'.2, hBB'.1, hBB'.2, hCC'.1, hCC'.2,
     hABC.1, hABC.2.1, hABC.2.2, hA'B'C'.1, hA'B'C'.2.1, hA'B'C'.2.2,
     hAB.1, hAB.2, hA'B'.1, hA'B'.2, hBC.1, hBC.2, hB'C'.1, hB'C'.2,
     hAC.1, hAC.2, hA'C'.1, hA'C'.2, hneAB, hneBC, Or.inr ⟨O₀, hconc⟩, hparAB, hparBC⟩

end DesarguesAPI

end DesarguesAxiom

section DilatationsAndTranslations

variable {P L : Type*} [Membership P L]

/-- A collineation `f` of an affine plane `(P, L)` is a *dilatation* if every line `l` is
parallel to its image `f.lineEquiv l`. -/
def IsDilatation (f : Collineation P L) : Prop :=
  ∀ l : L, Parallel P (f.lineEquiv l) l

/-- Definitional unfolding of `IsDilatation`. -/
lemma isDilatation_def (f : Collineation P L) :
    IsDilatation f = ∀ l : L, Parallel P (f.lineEquiv l) l := rfl

/-- Explicit characterization of `IsDilatation`. -/
@[simp] lemma isDilatation_iff {f : Collineation P L} :
    IsDilatation f ↔ ∀ l : L, Parallel P (f.lineEquiv l) l := Iff.rfl

/-- A collineation `f` of an affine plane `(P, L)` is a *translation* if it is a dilatation that is
either the identity `1` or has no fixed points. -/
def IsTranslation (f : Collineation P L) : Prop :=
  IsDilatation f ∧ (f = 1 ∨ ∀ p : P, f.pointEquiv p ≠ p)

/-- Definitional unfolding of `IsTranslation`. -/
lemma isTranslation_def (f : Collineation P L) :
    IsTranslation f = (IsDilatation f ∧ (f = 1 ∨ ∀ p : P, f.pointEquiv p ≠ p)) := rfl

/-- Explicit characterization of `IsTranslation`. -/
@[simp] lemma isTranslation_iff {f : Collineation P L} :
    IsTranslation f ↔ IsDilatation f ∧ (f = 1 ∨ ∀ p : P, f.pointEquiv p ≠ p) := Iff.rfl

/-- Every translation is a dilatation. -/
lemma IsTranslation.toIsDilatation {f : Collineation P L} (hf : IsTranslation f) : IsDilatation f :=
  hf.1

/-- A non-identity translation has no fixed points. -/
lemma IsTranslation.forall_ne_of_ne_one {f : Collineation P L} (hf : IsTranslation f)
    (hne : f ≠ 1) (p : P) : f.pointEquiv p ≠ p :=
  (hf.2.resolve_left hne) p

/-- The identity collineation `1` is a dilatation. -/
lemma isDilatation_one : IsDilatation (1 : Collineation P L) :=
  fun l ↦ Parallel.refl l

/-- Dilatations are closed under inversion. -/
lemma IsDilatation.inv {f : Collineation P L} (hf : IsDilatation f) :
    IsDilatation f⁻¹ := by
  intro l
  have h := hf (f⁻¹.lineEquiv l)
  have heq : f.lineEquiv (f⁻¹.lineEquiv l) = l := by
    change f.lineEquiv (f.lineEquiv.symm l) = l; simp
  rw [heq] at h
  exact h.symm

/-- Translations are closed under conjugation by arbitrary collineations. -/
lemma IsTranslation.conj {f : Collineation P L} (hf : IsTranslation f) (h : Collineation P L) :
    IsTranslation (h * f * h⁻¹) := by
  refine ⟨fun l ↦ ?_, ?_⟩
  · have hpar : Parallel P (f.lineEquiv (h⁻¹.lineEquiv l)) (h⁻¹.lineEquiv l) :=
      hf.1 (h⁻¹.lineEquiv l)
    have h1 := (h.toIso.parallel_iff (l₁ := f.lineEquiv (h⁻¹.lineEquiv l))
      (l₂ := h⁻¹.lineEquiv l)).mpr hpar
    have h2 : h.lineEquiv (h⁻¹.lineEquiv l) = l := h.lineEquiv.apply_symm_apply l
    rw [h2] at h1
    exact h1
  · rcases hf.2 with rfl | hfp
    · exact Or.inl (by group)
    · refine Or.inr fun p hfix ↦ hfp (h⁻¹.pointEquiv p) ?_
      exact h.pointEquiv.injective (hfix.trans (h.pointEquiv.apply_symm_apply p).symm)

variable [AffinePlane P L]

/-- Dilatations are closed under composition. -/
lemma IsDilatation.mul {f g : Collineation P L} (hf : IsDilatation f) (hg : IsDilatation g) :
    IsDilatation (f * g) :=
  fun l ↦ (hf (g.lineEquiv l)).trans (hg l)

/-- Point-pair characterization of `IsDilatation` (Definition 2 of Zaka and Peters): `f` is a
dilatation iff `f(PQ) ∥ PQ` for every pair of distinct points `P ≠ Q`. -/
lemma isDilatation_iff_forall_ne {f : Collineation P L} :
    IsDilatation f ↔
      ∀ {p q : P} (hne : p ≠ q), Parallel P (f.lineEquiv (lineThrough hne)) (lineThrough hne) := by
  refine ⟨fun hf _ _ hne ↦ hf (lineThrough hne), fun h l ↦ ?_⟩
  obtain ⟨p, q, hpq, hpl, hql⟩ := AffinePlane.exists_pair_mem_line (P := P) l
  rw [← lineThrough_eq_of_mem hpq hpl hql]
  exact h hpq

/-- A dilatation sends `lineThrough hne` to `lineThrough (f.pointEquiv.injective.ne hne)`. -/
lemma IsDilatation.lineEquiv_lineThrough (f : Collineation P L) {p q : P} (hne : p ≠ q) :
    f.lineEquiv (lineThrough hne) = lineThrough (f.pointEquiv.injective.ne hne) :=
  (eq_lineThrough_iff (f.pointEquiv.injective.ne hne)).mpr
    ⟨f.mem_iff.mpr (mem_lineThrough_left hne), f.mem_iff.mpr (mem_lineThrough_right hne)⟩

/-- For any dilatation `f` and distinct points `p ≠ q`, the image joining line is parallel to
`lineThrough hne`. -/
lemma IsDilatation.parallel_lineThrough {f : Collineation P L} (hf : IsDilatation f)
    {p q : P} (hne : p ≠ q) :
    Parallel (L := L) P (lineThrough (f.pointEquiv.injective.ne hne)) (lineThrough hne) := by
  rw [← IsDilatation.lineEquiv_lineThrough f hne]
  exact hf (lineThrough hne)

omit [AffinePlane P L] in
/-- If a dilatation `f` maps a point `p ∈ l` back into `l`, then `f` fixes `l` globally. -/
lemma IsDilatation.lineEquiv_eq_of_mem {f : Collineation P L} (hf : IsDilatation f)
    {p : P} {l : L} (hpl : p ∈ l) (hfpl : f.pointEquiv p ∈ l) : f.lineEquiv l = l :=
  (hf l).eq_of_mem (f.mem_iff.mpr hpl) hfpl

/-- Rigidity of dilatations: any dilatation fixing two distinct points is the identity. -/
theorem IsDilatation.eq_one_of_two_fixed {f : Collineation P L} (hf : IsDilatation f)
    {p q : P} (hpq : p ≠ q) (hp : f.pointEquiv p = p) (hq : f.pointEquiv q = q) : f = 1 := by
  have hfix_off : ∀ {a b x : P}, (hab : a ≠ b) → f.pointEquiv a = a → f.pointEquiv b = b →
      x ∉ lineThrough (L := L) hab → f.pointEquiv x = x := by
    intro a b x hab ha hb hx
    have hxa : x ≠ a := fun h ↦ hx (h ▸ mem_lineThrough_left (L := L) hab)
    have hxb : x ≠ b := fun h ↦ hx (h ▸ mem_lineThrough_right (L := L) hab)
    have hm1 : f.lineEquiv (lineThrough hxa) = lineThrough hxa :=
      hf.lineEquiv_eq_of_mem (mem_lineThrough_right hxa)
        (by rw [ha]; exact mem_lineThrough_right hxa)
    have hm2 : f.lineEquiv (lineThrough hxb) = lineThrough hxb :=
      hf.lineEquiv_eq_of_mem (mem_lineThrough_right hxb)
        (by rw [hb]; exact mem_lineThrough_right hxb)
    have hmne : lineThrough (L := L) hxa ≠ lineThrough hxb := by
      intro heq
      have hbl : b ∈ lineThrough hxa := heq ▸ mem_lineThrough_right hxb
      have hl_eq : lineThrough hab = lineThrough hxa :=
        lineThrough_eq_of_mem hab (mem_lineThrough_right hxa) hbl
      exact hx (hl_eq ▸ mem_lineThrough_left hxa)
    have hxam : x ∈ lineThrough (L := L) hxa := mem_lineThrough_left hxa
    have hxbm : x ∈ lineThrough (L := L) hxb := mem_lineThrough_left hxb
    exact PartialLinear.eq_of_ne_line (P := P) (L := L) hmne
      (hm1 ▸ (f.mem_iff (l := lineThrough (L := L) hxa)).mpr hxam) hxam
      (hm2 ▸ (f.mem_iff (l := lineThrough (L := L) hxb)).mpr hxbm) hxbm
  obtain ⟨r, hr⟩ := Nondegenerate.exists_point (P := P) (lineThrough (L := L) hpq)
  have hfr : f.pointEquiv r = r := hfix_off hpq hp hq hr
  have hpr : p ≠ r := fun h ↦ hr (h ▸ mem_lineThrough_left hpq)
  have hpt : ∀ x : P, f.pointEquiv x = x := by
    intro x
    by_cases hxl : x ∈ lineThrough (L := L) hpq
    · rcases eq_or_ne x p with rfl | hxp
      · exact hp
      · refine hfix_off hpr hp hfr fun hxr ↦ hr ?_
        have hl_eq1 : lineThrough (L := L) hxp = lineThrough (L := L) hpr :=
          lineThrough_eq_of_mem hxp hxr (mem_lineThrough_left hpr)
        have hl_eq2 : lineThrough (L := L) hxp = lineThrough (L := L) hpq :=
          lineThrough_eq_of_mem hxp hxl (mem_lineThrough_left hpq)
        exact hl_eq2 ▸ (hl_eq1 ▸ mem_lineThrough_right hpr)
    · exact hfix_off hpq hp hq hxl
  refine Collineation.ext (Equiv.ext hpt) (Equiv.ext fun l ↦ ?_)
  obtain ⟨x, y, hxy, hxl, hyl⟩ := AffinePlane.exists_pair_mem_line (P := P) l
  exact lineThrough_eq_of_mem hxy
    (hpt x ▸ f.mem_iff.mpr hxl) (hpt y ▸ f.mem_iff.mpr hyl) |>.symm.trans
    (lineThrough_eq_of_mem hxy hxl hyl)

/-- For a non-identity translation `f`, the trace line `lineThrough (p ≠ f p)` is invariant under
`f`. -/
lemma IsTranslation.lineEquiv_trace {f : Collineation P L} (hf : IsTranslation f)
    (hne : f ≠ 1) (p : P) :
    f.lineEquiv (lineThrough (hf.forall_ne_of_ne_one hne p).symm) =
      lineThrough (hf.forall_ne_of_ne_one hne p).symm :=
  hf.1.lineEquiv_eq_of_mem
    (mem_lineThrough_left (hf.forall_ne_of_ne_one hne p).symm)
    (mem_lineThrough_right (hf.forall_ne_of_ne_one hne p).symm)

/-- All trace lines `lineThrough (p ≠ f p)` of a non-identity translation `f` are parallel. -/
theorem IsTranslation.parallel_trace {f : Collineation P L} (hf : IsTranslation f)
    (hne : f ≠ 1) (p q : P) :
    Parallel (L := L) P (lineThrough (hf.forall_ne_of_ne_one hne p).symm)
      (lineThrough (hf.forall_ne_of_ne_one hne q).symm) := by
  set lp := lineThrough (P := P) (L := L) (hf.forall_ne_of_ne_one hne p).symm
  set lq := lineThrough (P := P) (L := L) (hf.forall_ne_of_ne_one hne q).symm
  by_cases heq : lp = lq
  · exact heq ▸ Parallel.refl lp
  · refine Or.inr fun x ⟨hxp, hxq⟩ ↦ ?_
    have hfxp : f.pointEquiv x ∈ lp := by
      dsimp only [lp]; rw [← hf.lineEquiv_trace hne p]; exact f.mem_iff.mpr hxp
    have hfxq : f.pointEquiv x ∈ lq := by
      dsimp only [lq]; rw [← hf.lineEquiv_trace hne q]; exact f.mem_iff.mpr hxq
    exact hf.forall_ne_of_ne_one hne x
      (PartialLinear.eq_of_ne_line heq hfxp hxp hfxq hxq)

omit [AffinePlane P L] in
/-- The identity collineation is a translation. -/
lemma IsTranslation.one : IsTranslation (1 : Collineation P L) :=
  ⟨isDilatation_one, Or.inl rfl⟩

omit [AffinePlane P L] in
/-- Translations are closed under inversion. -/
lemma IsTranslation.inv {f : Collineation P L} (hf : IsTranslation f) :
    IsTranslation f⁻¹ := by
  refine ⟨hf.1.inv, ?_⟩
  rcases hf.2 with rfl | hfp
  · exact Or.inl inv_one
  · refine Or.inr fun p hfix ↦ hfp (f⁻¹.pointEquiv p) ?_
    have h1 : f.pointEquiv (f⁻¹.pointEquiv p) = p := f.pointEquiv.apply_symm_apply p
    exact h1.trans hfix.symm

/-- Translations are closed under composition. -/
lemma IsTranslation.mul {f g : Collineation P L} (hf : IsTranslation f) (hg : IsTranslation g) :
    IsTranslation (f * g) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  by_cases hfp : ∀ p : P, (f * g).pointEquiv p ≠ p
  · exact Or.inr hfp
  · refine Or.inl ?_
    push Not at hfp
    obtain ⟨A, hA⟩ := hfp
    rcases eq_or_ne f 1 with rfl | hf1
    · rw [one_mul] at hA ⊢
      rcases hg.2 with rfl | hgfp
      · rfl
      · exact False.elim (hgfp A hA)
    · rcases eq_or_ne g 1 with rfl | hg1
      · rw [mul_one] at hA ⊢
        rcases hf.2 with rfl | hffp
        · rfl
        · exact False.elim (hffp A hA)
      · set A' := g.pointEquiv A
        have hAA' : A ≠ A' := (hg.forall_ne_of_ne_one hg1 A).symm
        have hfA' : f.pointEquiv A' = A := hA
        set l₀ := lineThrough (P := P) (L := L) hAA'
        obtain ⟨B, hBl₀⟩ := Nondegenerate.exists_point (P := P) l₀
        have hAB : A ≠ B := fun h ↦ hBl₀ (h ▸ mem_lineThrough_left hAA')
        set B' := g.pointEquiv B
        have hBB' : B ≠ B' := (hg.forall_ne_of_ne_one hg1 B).symm
        have hA'B' : A' ≠ B' := g.pointEquiv.injective.ne hAB
        have hl₀_eq : lineThrough (hf.forall_ne_of_ne_one hf1 A').symm = l₀ := by
          rw [lineThrough_symm]
          refine lineThrough_eq_of_mem (hf.forall_ne_of_ne_one hf1 A')
            ?_ (mem_lineThrough_right hAA')
          rw [hfA']; exact mem_lineThrough_left hAA'
        have htr_B' : Parallel P
            (lineThrough (hf.forall_ne_of_ne_one hf1 B').symm) l₀ := by
          rw [← hl₀_eq]; exact hf.parallel_trace hf1 B' A'
        have htr_gB : Parallel P (lineThrough hBB') l₀ := hg.parallel_trace hg1 B A
        have hl₁_eq : lineThrough (L := L) hBB' =
            lineThrough (L := L) (hf.forall_ne_of_ne_one hf1 B').symm :=
          (htr_gB.trans htr_B'.symm).eq_of_mem
            (mem_lineThrough_right hBB') (mem_lineThrough_left _)
        have hfB'_mem1 : f.pointEquiv B' ∈ lineThrough (L := L) hBB' := by
          rw [hl₁_eq]; exact mem_lineThrough_right (hf.forall_ne_of_ne_one hf1 B').symm
        have hpar_AB : Parallel (L := L) P
            (lineThrough (L := L) hA'B') (lineThrough (L := L) hAB) :=
          IsDilatation.parallel_lineThrough (f := g) hg.1 hAB
        have hpar_fA'B' : Parallel P
            (f.lineEquiv (lineThrough (L := L) hA'B')) (lineThrough hAB) :=
          (hf.1 (lineThrough (L := L) hA'B')).trans hpar_AB
        have hfA'B'_eq : f.lineEquiv (lineThrough hA'B') = lineThrough hAB :=
          hpar_fA'B'.eq_of_mem
            (hfA' ▸ f.mem_iff.mpr (mem_lineThrough_left hA'B'))
            (mem_lineThrough_left hAB)
        have hfB'_mem2 : f.pointEquiv B' ∈ lineThrough hAB :=
          hfA'B'_eq ▸ f.mem_iff.mpr (mem_lineThrough_right hA'B')
        have hl_ne : lineThrough (L := L) hBB' ≠ lineThrough hAB := by
          intro heq
          have hA_mem : A ∈ lineThrough (L := L) hBB' := heq ▸ mem_lineThrough_left hAB
          have h0 : lineThrough (L := L) hBB' = l₀ :=
            htr_gB.eq_of_mem hA_mem (mem_lineThrough_left hAA')
          exact hBl₀ (h0 ▸ mem_lineThrough_left hBB')
        have hfB' : f.pointEquiv B' = B :=
          PartialLinear.eq_of_ne_line hl_ne hfB'_mem1 (mem_lineThrough_left hBB')
            hfB'_mem2 (mem_lineThrough_right hAB)
        exact (hf.1.mul hg.1).eq_one_of_two_fixed hAB hA hfB'

end DilatationsAndTranslations

section DilatationsAndTranslationsGroup

variable (P L : Type*) [Membership P L]

/-- The dilatation subgroup `Dil_A` of the collineation group of `(P, L)` (Section 1.2,
Bullet 1). -/
def dilatationSubgroup [AffinePlane P L] : Subgroup (Collineation P L) where
  carrier := {f | IsDilatation f}
  one_mem' := isDilatation_one
  mul_mem' hf hg := hf.mul hg
  inv_mem' hf := hf.inv

/-- Membership in `dilatationSubgroup P L`. -/
@[simp] lemma mem_dilatationSubgroup_iff [AffinePlane P L] {f : Collineation P L} :
    f ∈ dilatationSubgroup P L ↔ IsDilatation f := Iff.rfl

/-- The translation subgroup `Tr_A` of the collineation group of a Desarguesian affine plane
`(P, L)` (Section 1.2, Bullet 2). -/
def translationSubgroup [AffinePlane P L] : Subgroup (Collineation P L) where
  carrier := {f | IsTranslation f}
  one_mem' := IsTranslation.one
  mul_mem' hf hg := hf.mul hg
  inv_mem' hf := hf.inv

/-- Membership in `translationSubgroup P L`. -/
@[simp] lemma mem_translationSubgroup_iff [AffinePlane P L]
    {f : Collineation P L} :
    f ∈ translationSubgroup P L ↔ IsTranslation f := Iff.rfl

/-- Every translation belongs to the dilatation subgroup. -/
theorem translationSubgroup_le_dilatationSubgroup [AffinePlane P L] :
    translationSubgroup P L ≤ dilatationSubgroup P L :=
  fun _ hf ↦ hf.1

/-- The translation subgroup is normal in the collineation group (and hence in the dilatation
subgroup) (Section 1.2, Bullet 3). -/
theorem translationSubgroup_normal [AffinePlane P L] :
    (translationSubgroup P L).Normal where
  conj_mem _ hf h := hf.conj h

end DilatationsAndTranslationsGroup

section CoordinateDivisionRingPlane

/-- Left scalar multiplication of a vector in `K × K` by `c : K` over a division ring `K`. -/
def leftVecSmul {K : Type*} [Mul K] (c : K) (v : K × K) : K × K :=
  (c * v.1, c * v.2)

/-- Definitional unfolding of `leftVecSmul`. -/
lemma leftVecSmul_def {K : Type*} [Mul K] (c : K) (v : K × K) :
    leftVecSmul c v = (c * v.1, c * v.2) := rfl

section LeftVecHelpers

variable {K : Type*} [DivisionRing K]

private lemma leftVecSmul_zero (v : K × K) : leftVecSmul (0 : K) v = 0 := by
  ext <;> simp [leftVecSmul]

private lemma leftVecSmul_one (v : K × K) : leftVecSmul (1 : K) v = v := by
  ext <;> simp [leftVecSmul]

private lemma leftVecSmul_add (c₁ c₂ : K) (v : K × K) :
    leftVecSmul (c₁ + c₂) v = leftVecSmul c₁ v + leftVecSmul c₂ v := by
  ext <;> simp [leftVecSmul, add_mul]

private lemma leftVecSmul_sub (c₁ c₂ : K) (v : K × K) :
    leftVecSmul (c₁ - c₂) v = leftVecSmul c₁ v - leftVecSmul c₂ v := by
  ext <;> simp [leftVecSmul, sub_mul]

private lemma leftVecSmul_sub_right (c : K) (v w : K × K) :
    leftVecSmul c (v - w) = leftVecSmul c v - leftVecSmul c w := by
  ext <;> simp [leftVecSmul, mul_sub]

private lemma leftVecSmul_mul (c₁ c₂ : K) (v : K × K) :
    leftVecSmul (c₁ * c₂) v = leftVecSmul c₁ (leftVecSmul c₂ v) := by
  ext <;> simp [leftVecSmul, mul_assoc]

private lemma leftVecSmul_eq_zero_iff {c : K} {v : K × K} :
    leftVecSmul c v = 0 ↔ c = 0 ∨ v = 0 := by
  simp only [leftVecSmul, mul_eq_zero, Prod.eq_iff_fst_eq_snd_eq, Prod.fst_zero, Prod.snd_zero]
  exact or_and_left.symm

private lemma leftVecSmul_left_injective {v : K × K} (hv : v ≠ 0) :
    Function.Injective (fun c : K ↦ leftVecSmul c v) := by
  intro c₁ c₂ h
  dsimp only at h
  have h0 : leftVecSmul (c₁ - c₂) v = 0 := by rw [leftVecSmul_sub, h, sub_self]
  exact sub_eq_zero.mp ((leftVecSmul_eq_zero_iff.mp h0).resolve_right hv)

end LeftVecHelpers

/-- An affine line in `K × K` over a division ring `K`, represented as a left-affine translate
`{p₀ + c • v | c : K}` with nonzero direction vector `v ≠ 0`. -/
structure LeftAffineLine (K : Type*) [DivisionRing K] where
  /-- Underlying point set of the line in `K × K`. -/
  carrier : Set (K × K)
  /-- Parametric representation `p₀ + K • v` with `v ≠ 0`. -/
  exists_param : ∃ p₀ v : K × K, v ≠ 0 ∧ carrier = {p | ∃ c : K, p = p₀ + leftVecSmul c v}

namespace LeftAffineLine

variable {K : Type*} [DivisionRing K]

/-- Two `LeftAffineLine`s with the same carrier set are equal. -/
@[ext] theorem ext {l₁ l₂ : LeftAffineLine K} (h : l₁.carrier = l₂.carrier) : l₁ = l₂ := by
  cases l₁; cases l₂; congr

/-- Point-line incidence on `(K × K, LeftAffineLine K)`. -/
instance instMembership : Membership (K × K) (LeftAffineLine K) :=
  ⟨fun l p ↦ p ∈ l.carrier⟩

/-- Characterization of incidence in `LeftAffineLine K`. -/
@[simp] lemma mem_iff {p : K × K} {l : LeftAffineLine K} : p ∈ l ↔ p ∈ l.carrier := Iff.rfl

/-- Construct the left-affine line through `p₀` with nonzero direction vector `v`. -/
def mkLine (p₀ v : K × K) (hv : v ≠ 0) : LeftAffineLine K where
  carrier := {p | ∃ c : K, p = p₀ + leftVecSmul c v}
  exists_param := ⟨p₀, v, hv, rfl⟩

/-- Incidence characterization for `LeftAffineLine.mkLine`. -/
lemma mem_mkLine_iff {p p₀ v : K × K} {hv : v ≠ 0} :
    p ∈ mkLine p₀ v hv ↔ ∃ c : K, p = p₀ + leftVecSmul c v := Iff.rfl

private lemma carrier_eq_of_mem {l : LeftAffineLine K} {p : K × K} (hp : p ∈ l) :
    ∃ v : K × K, v ≠ 0 ∧ l.carrier = {q | ∃ c : K, q = p + leftVecSmul c v} := by
  obtain ⟨p₀, v, hv, hcar⟩ := l.exists_param
  have hp0 : p ∈ {q | ∃ c : K, q = p₀ + leftVecSmul c v} := hcar ▸ hp
  obtain ⟨c₀, rfl⟩ := hp0
  refine ⟨v, hv, hcar.trans (Set.ext fun q ↦ ⟨?_, ?_⟩)⟩
  · rintro ⟨c, rfl⟩
    refine ⟨c - c₀, ?_⟩
    rw [leftVecSmul_sub]
    abel
  · rintro ⟨c, rfl⟩
    refine ⟨c + c₀, ?_⟩
    rw [leftVecSmul_add]
    abel

private lemma carrier_eq_of_mem_mem {l : LeftAffineLine K} {p q : K × K}
    (hp : p ∈ l) (hq : q ∈ l) (hpq : p ≠ q) :
    l.carrier = {r | ∃ c : K, r = p + leftVecSmul c (q - p)} := by
  obtain ⟨v, hv, hcar⟩ := carrier_eq_of_mem hp
  obtain ⟨c₀, hq_eq⟩ := (hcar ▸ hq : q ∈ {r | ∃ c : K, r = p + leftVecSmul c v})
  have hqp : q - p = leftVecSmul c₀ v := sub_eq_iff_eq_add'.mpr hq_eq
  have hc₀ : c₀ ≠ 0 := fun h0 ↦ hpq (hq_eq.trans (by simp [h0, leftVecSmul_zero])).symm
  refine hcar.trans (Set.ext fun r ↦ ⟨?_, ?_⟩)
  · rintro ⟨c, rfl⟩
    refine ⟨c * c₀⁻¹, ?_⟩
    rw [hqp, ← leftVecSmul_mul, mul_assoc, inv_mul_cancel₀ hc₀, mul_one]
  · rintro ⟨c, rfl⟩
    refine ⟨c * c₀, ?_⟩
    rw [hqp, ← leftVecSmul_mul]

private lemma mkLine_eq_of_smul {p₀ v₁ v₂ : K × K} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0}
    {α : K} (hα : α ≠ 0) (hv : v₂ = leftVecSmul α v₁) :
    mkLine p₀ v₁ hv₁ = mkLine p₀ v₂ hv₂ := by
  ext r
  simp only [hv]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c * α⁻¹, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c * α, ?_⟩⟩
  · rw [hc]; congr 1
    rw [← leftVecSmul_mul, mul_assoc, inv_mul_cancel₀ hα, mul_one]
  · rwa [leftVecSmul_mul]

private lemma parallel_mkLine_iff {p₁ v₁ p₂ v₂ : K × K} {hv₁ : v₁ ≠ 0} {hv₂ : v₂ ≠ 0} :
    Parallel (K × K) (mkLine p₁ v₁ hv₁) (mkLine p₂ v₂ hv₂) ↔
      ∃ α : K, α ≠ 0 ∧ v₂ = leftVecSmul α v₁ := by
  refine ⟨fun hpar ↦ ?_, fun ⟨α, hα, hv⟩ ↦ ?_⟩
  · by_cases heq : mkLine p₁ v₁ hv₁ = mkLine p₂ v₂ hv₂
    · have hp₂_mem : p₂ ∈ mkLine p₁ v₁ hv₁ := heq ▸ ⟨0, by simp [leftVecSmul_zero]⟩
      have hp₂v_mem : p₂ + v₂ ∈ mkLine p₁ v₁ hv₁ := heq ▸ ⟨1, by simp [leftVecSmul_one]⟩
      obtain ⟨c₀, hc₀⟩ := hp₂_mem
      obtain ⟨c₁, hc₁⟩ := hp₂v_mem
      have hv_eq : v₂ = leftVecSmul (c₁ - c₀) v₁ := by
        rw [leftVecSmul_sub]
        have : p₂ + v₂ - p₂ = (p₁ + leftVecSmul c₁ v₁) - (p₁ + leftVecSmul c₀ v₁) := by
          rw [hc₁, hc₀]
        simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
      have hc_ne : c₁ - c₀ ≠ 0 := fun h0 ↦ hv₂ (hv_eq.trans (by simp [h0, leftVecSmul_zero]))
      exact ⟨c₁ - c₀, hc_ne, hv_eq⟩
    · have hdisj : ∀ q : K × K, ¬ (q ∈ mkLine p₁ v₁ hv₁ ∧ q ∈ mkLine p₂ v₂ hv₂) :=
        hpar.resolve_left heq
      by_contra hno
      push Not at hno
      set d := p₂ - p₁
      by_cases hv₁1 : v₁.1 = 0
      · have hv₁2 : v₁.2 ≠ 0 := fun h2 ↦ hv₁ (Prod.ext hv₁1 h2)
        have hv₂1 : v₂.1 ≠ 0 := by
          intro h21
          refine hno (v₂.2 * v₁.2⁻¹) (mul_ne_zero (fun h22 ↦ hv₂ (Prod.ext h21 h22))
            (inv_ne_zero hv₁2)) ?_
          ext <;> simp [leftVecSmul, hv₁1, h21, mul_assoc, inv_mul_cancel₀ hv₁2]
        let t : K := -(d.1 * v₂.1⁻¹)
        let s : K := (d.2 + t * v₂.2) * v₁.2⁻¹
        refine hdisj (p₁ + leftVecSmul s v₁) ⟨⟨s, rfl⟩, ⟨t, ?_⟩⟩
        ext
        · dsimp [leftVecSmul, t, d]
          rw [hv₁1, mul_zero, add_zero, neg_mul, mul_assoc, inv_mul_cancel₀ hv₂1, mul_one]
          abel
        · dsimp [leftVecSmul, s, d]
          rw [mul_assoc, inv_mul_cancel₀ hv₁2, mul_one]
          abel
      · set Δ := v₂.1 * v₁.1⁻¹ * v₁.2 - v₂.2
        have hΔ : Δ ≠ 0 := by
          intro h0
          have h2 : v₂.2 = v₂.1 * v₁.1⁻¹ * v₁.2 := (sub_eq_zero.mp h0).symm
          have h1 : v₂.1 = v₂.1 * v₁.1⁻¹ * v₁.1 := by
            rw [mul_assoc, inv_mul_cancel₀ hv₁1, mul_one]
          have hα : v₂.1 * v₁.1⁻¹ ≠ 0 := by
            intro hα0
            apply hv₂; ext
            · dsimp; rw [h1, hα0, zero_mul]
            · dsimp; rw [h2, hα0, zero_mul]
          exact hno (v₂.1 * v₁.1⁻¹) hα (Prod.ext h1 h2)
        let t : K := (d.2 - d.1 * v₁.1⁻¹ * v₁.2) * Δ⁻¹
        let s : K := (d.1 + t * v₂.1) * v₁.1⁻¹
        refine hdisj (p₁ + leftVecSmul s v₁) ⟨⟨s, rfl⟩, ⟨t, ?_⟩⟩
        ext
        · dsimp [leftVecSmul, s, d]
          rw [mul_assoc, inv_mul_cancel₀ hv₁1, mul_one]
          abel
        · dsimp [leftVecSmul, s]
          have hs2 : (d.1 + t * v₂.1) * v₁.1⁻¹ * v₁.2 =
              d.1 * v₁.1⁻¹ * v₁.2 + t * (v₂.1 * v₁.1⁻¹ * v₁.2) := by
            simp only [add_mul, mul_assoc]
          have htΔ : t * Δ = d.2 - d.1 * v₁.1⁻¹ * v₁.2 := by
            dsimp [t]; rw [mul_assoc, inv_mul_cancel₀ hΔ, mul_one]
          have hΔ_eq : t * (v₂.1 * v₁.1⁻¹ * v₁.2) = t * v₂.2 + t * Δ := by
            dsimp [Δ]; rw [mul_sub]; abel
          rw [hs2, hΔ_eq, htΔ]
          dsimp [d]
          abel
  · by_cases hdisj : ∀ q : K × K, ¬ (q ∈ mkLine p₁ v₁ hv₁ ∧ q ∈ mkLine p₂ v₂ hv₂)
    · exact Or.inr hdisj
    · push Not at hdisj
      obtain ⟨q, hq₁, hq₂⟩ := hdisj
      obtain ⟨u₁, hu₁, hc₁⟩ := carrier_eq_of_mem hq₁
      obtain ⟨u₂, hu₂, hc₂⟩ := carrier_eq_of_mem hq₂
      have hq₁_v : q + v₁ ∈ mkLine p₁ v₁ hv₁ := by
        obtain ⟨c, rfl⟩ := hq₁
        refine ⟨c + 1, ?_⟩; rw [leftVecSmul_add, leftVecSmul_one]; abel
      have hq₂_v : q + v₂ ∈ mkLine p₂ v₂ hv₂ := by
        obtain ⟨c, rfl⟩ := hq₂
        refine ⟨c + 1, ?_⟩; rw [leftVecSmul_add, leftVecSmul_one]; abel
      obtain ⟨a₁, ha₁⟩ := (hc₁ ▸ hq₁_v : q + v₁ ∈ {r | ∃ c : K, r = q + leftVecSmul c u₁})
      obtain ⟨a₂, ha₂⟩ := (hc₂ ▸ hq₂_v : q + v₂ ∈ {r | ∃ c : K, r = q + leftVecSmul c u₂})
      have hv₁_u : v₁ = leftVecSmul a₁ u₁ := add_left_cancel ha₁
      have hv₂_u : v₂ = leftVecSmul a₂ u₂ := add_left_cancel ha₂
      have ha₁_ne : a₁ ≠ 0 := fun h0 ↦ hv₁ (hv₁_u.trans (by simp [h0, leftVecSmul_zero]))
      have ha₂_ne : a₂ ≠ 0 := fun h0 ↦ hv₂ (hv₂_u.trans (by simp [h0, leftVecSmul_zero]))
      refine Or.inl (ext (hc₁.trans ((congrArg LeftAffineLine.carrier
        (mkLine_eq_of_smul (hv₁ := hu₁) (hv₂ := hu₂)
          (mul_ne_zero (mul_ne_zero (inv_ne_zero ha₂_ne) hα) ha₁_ne) ?_)).trans
        hc₂.symm)))
      rw [leftVecSmul_mul, leftVecSmul_mul, ← hv₁_u, ← hv, hv₂_u, ← leftVecSmul_mul,
        inv_mul_cancel₀ ha₂_ne, leftVecSmul_one]

/-- `(K × K, LeftAffineLine K)` is a combinatorial `AffinePlane` over any `DivisionRing K`. -/
instance instAffinePlane : AffinePlane (K × K) (LeftAffineLine K) := by
  refine AffinePlane.of_playfair ?_ ?_ ?_
  · intro p₁ p₂ hne
    have hv : p₂ - p₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    refine ⟨mkLine p₁ (p₂ - p₁) hv, ⟨⟨0, by simp [leftVecSmul_zero]⟩,
      ⟨1, by simp [leftVecSmul_one]⟩⟩, fun l ⟨hp₁, hp₂⟩ ↦ ?_⟩
    exact ext (carrier_eq_of_mem_mem hp₁ hp₂ hne)
  · intro l p hpl
    obtain ⟨p₀, v, hv, hcar⟩ := l.exists_param
    have hl_eq : l = mkLine p₀ v hv := ext hcar
    refine ⟨mkLine p v hv, ⟨⟨0, by simp [leftVecSmul_zero]⟩, fun q ⟨hqm, hql⟩ ↦ ?_⟩, ?_⟩
    · have hpar : Parallel (K × K) (mkLine p v hv) (mkLine p₀ v hv) :=
        parallel_mkLine_iff.mpr ⟨1, one_ne_zero, (leftVecSmul_one v).symm⟩
      rw [← hl_eq] at hpar
      exact hpl ((hpar.eq_of_mem hqm hql) ▸ ⟨0, by simp [leftVecSmul_zero]⟩)
    · rintro m ⟨hpm, hdisj⟩
      obtain ⟨w, hw, hcm⟩ := carrier_eq_of_mem hpm
      have hm_eq : m = mkLine p w hw := ext hcm
      have hpar : Parallel (K × K) (mkLine p w hw) (mkLine p₀ v hv) :=
        Or.inr fun q ⟨hq₁, hq₂⟩ ↦ hdisj q ⟨hm_eq ▸ hq₁, hl_eq ▸ hq₂⟩
      obtain ⟨α, hα, hv_eq⟩ := parallel_mkLine_iff.mp hpar
      exact hm_eq.trans (mkLine_eq_of_smul hα hv_eq)
  · refine ⟨(0, 0), (1, 0), (0, 1), by simp, by simp, by simp, ?_⟩
    rintro ⟨l, h0, h1, h2⟩
    have hcar := carrier_eq_of_mem_mem h0 h1 (by simp)
    obtain ⟨c, hc⟩ :=
      (hcar ▸ h2 : (0, 1) ∈ {r | ∃ c : K, r = (0, 0) + leftVecSmul c ((1, 0) - (0, 0))})
    have h2' := congrArg Prod.snd hc
    simp [leftVecSmul] at h2'

/-- Over any `DivisionRing K`, `(K × K, LeftAffineLine K)` satisfies Desargues' Axiom. -/
instance instIsDesarguesian : IsDesarguesian (K × K) (LeftAffineLine K) where
  desargues {A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C'} h := by
    rcases h with ⟨h12, h23, h13, hA_AA', hA'_AA', hB_BB', hB'_BB', hC_CC', hC'_CC',
      hAB_ne, hBC_ne, hAC_ne, hA'B'_ne, hB'C'_ne, hA'C'_ne,
      hA_AB, hB_AB, hA'_A'B', hB'_A'B', hB_BC, hC_BC, hB'_B'C', hC'_B'C',
      hA_AC, hC_AC, hA'_A'C', hC'_A'C', hneAB, hneBC, hpersp, hparAB, hparBC⟩
    have hlAB : lAB = mkLine A (B - A) (sub_ne_zero.mpr hAB_ne.symm) :=
      ext (carrier_eq_of_mem_mem hA_AB hB_AB hAB_ne)
    have hlA'B' : lA'B' = mkLine A' (B' - A') (sub_ne_zero.mpr hA'B'_ne.symm) :=
      ext (carrier_eq_of_mem_mem hA'_A'B' hB'_A'B' hA'B'_ne)
    have hlBC : lBC = mkLine B (C - B) (sub_ne_zero.mpr hBC_ne.symm) :=
      ext (carrier_eq_of_mem_mem hB_BC hC_BC hBC_ne)
    have hlB'C' : lB'C' = mkLine B' (C' - B') (sub_ne_zero.mpr hB'C'_ne.symm) :=
      ext (carrier_eq_of_mem_mem hB'_B'C' hC'_B'C' hB'C'_ne)
    have hlAC : lAC = mkLine A (C - A) (sub_ne_zero.mpr hAC_ne.symm) :=
      ext (carrier_eq_of_mem_mem hA_AC hC_AC hAC_ne)
    have hlA'C' : lA'C' = mkLine A' (C' - A') (sub_ne_zero.mpr hA'C'_ne.symm) :=
      ext (carrier_eq_of_mem_mem hA'_A'C' hC'_A'C' hA'C'_ne)
    rw [hlAB, hlA'B'] at hparAB
    rw [hlBC, hlB'C'] at hparBC
    rw [hlAC, hlA'C']
    obtain ⟨α, hα, hBA_eq⟩ := parallel_mkLine_iff.mp hparAB
    obtain ⟨β, hβ, hCB_eq⟩ := parallel_mkLine_iff.mp hparBC
    have hB_ne_B' : B ≠ B' := by
      intro hBB'
      have hl_eq : mkLine A (B - A) (sub_ne_zero.mpr hAB_ne.symm) =
          mkLine A' (B' - A') (sub_ne_zero.mpr hA'B'_ne.symm) :=
        hparAB.eq_of_mem (p := B)
          (mem_mkLine_iff.mpr ⟨(1 : K), by rw [leftVecSmul_one]; abel⟩)
          (mem_mkLine_iff.mpr ⟨(1 : K), by rw [leftVecSmul_one, hBB']; abel⟩)
      exact hneAB (hlAB.trans (hl_eq.trans hlA'B'.symm))
    rcases hpersp with ⟨hpar12, hpar23⟩ | ⟨O₀, hO_AA', hO_BB', hO_CC'⟩
    · have hA_ne_A' : A ≠ A' := by
        intro hAA'
        have hl_eq : mkLine A (B - A) (sub_ne_zero.mpr hAB_ne.symm) =
            mkLine A' (B' - A') (sub_ne_zero.mpr hA'B'_ne.symm) :=
          hparAB.eq_of_mem (p := A)
            (mem_mkLine_iff.mpr ⟨(0 : K), by simp [leftVecSmul_zero]⟩)
            (mem_mkLine_iff.mpr ⟨(0 : K), by rw [leftVecSmul_zero, add_zero, hAA']⟩)
        exact hneAB (hlAB.trans (hl_eq.trans hlA'B'.symm))
      have hC_ne_C' : C ≠ C' := by
        intro hCC'
        have hl_eq : mkLine B (C - B) (sub_ne_zero.mpr hBC_ne.symm) =
            mkLine B' (C' - B') (sub_ne_zero.mpr hB'C'_ne.symm) :=
          hparBC.eq_of_mem (p := C)
            (mem_mkLine_iff.mpr ⟨(1 : K), by rw [leftVecSmul_one]; abel⟩)
            (mem_mkLine_iff.mpr ⟨(1 : K), by rw [leftVecSmul_one, hCC']; abel⟩)
        exact hneBC (hlBC.trans (hl_eq.trans hlB'C'.symm))
      have hlAA' : lAA' = mkLine A (A' - A) (sub_ne_zero.mpr hA_ne_A'.symm) :=
        ext (carrier_eq_of_mem_mem hA_AA' hA'_AA' hA_ne_A')
      have hlBB' : lBB' = mkLine B (B' - B) (sub_ne_zero.mpr hB_ne_B'.symm) :=
        ext (carrier_eq_of_mem_mem hB_BB' hB'_BB' hB_ne_B')
      have hlCC' : lCC' = mkLine C (C' - C) (sub_ne_zero.mpr hC_ne_C'.symm) :=
        ext (carrier_eq_of_mem_mem hC_CC' hC'_CC' hC_ne_C')
      have hpar12_mk := hpar12
      rw [hlAA', hlBB'] at hpar12_mk
      have hpar23_mk := hpar23
      rw [hlBB', hlCC'] at hpar23_mk
      obtain ⟨s, hs, hBB'_vec⟩ := parallel_mkLine_iff.mp hpar12_mk
      obtain ⟨t', ht', hCC'_vec0⟩ := parallel_mkLine_iff.mp hpar23_mk
      have hCC'_vec : C' - C = leftVecSmul (t' * s) (A' - A) := by
        rw [hCC'_vec0, hBB'_vec, ← leftVecSmul_mul]
      set u := A' - A
      have hu : u ≠ 0 := sub_ne_zero.mpr hA_ne_A'.symm
      set t := t' * s
      have hdiff1 : leftVecSmul (α - 1) (B - A) = leftVecSmul (s - 1) u := by
        rw [leftVecSmul_sub, leftVecSmul_one, ← hBA_eq,
          leftVecSmul_sub, leftVecSmul_one, ← hBB'_vec]
        ext <;> dsimp [u] <;> abel
      have hs1 : s = 1 := by
        by_contra hs_ne
        have hα_ne : α - 1 ≠ 0 := by
          intro h0
          rw [h0, leftVecSmul_zero] at hdiff1
          rcases leftVecSmul_eq_zero_iff.mp hdiff1.symm with hs0 | hu0
          · exact hs_ne (sub_eq_zero.mp hs0)
          · exact hu hu0
        have hB_in_AA' : B ∈ lAA' := by
          rw [hlAA', mem_mkLine_iff]
          refine ⟨(α - 1)⁻¹ * (s - 1), ?_⟩
          have hBA_u : B - A = leftVecSmul ((α - 1)⁻¹ * (s - 1)) u := by
            calc B - A = leftVecSmul (1 : K) (B - A) := (leftVecSmul_one _).symm
              _ = leftVecSmul ((α - 1)⁻¹ * (α - 1)) (B - A) := by
                rw [inv_mul_cancel₀ hα_ne]
              _ = leftVecSmul (α - 1)⁻¹ (leftVecSmul (α - 1) (B - A)) := by
                rw [leftVecSmul_mul]
              _ = leftVecSmul ((α - 1)⁻¹ * (s - 1)) u := by
                rw [hdiff1, ← leftVecSmul_mul]
          exact eq_add_of_sub_eq' hBA_u
        exact h12 (hpar12.eq_of_mem hB_in_AA' hB_BB')
      have hα1 : α = 1 := by
        rw [hs1, sub_self, leftVecSmul_zero] at hdiff1
        exact sub_eq_zero.mp ((leftVecSmul_eq_zero_iff.mp hdiff1).resolve_right
          (sub_ne_zero.mpr hAB_ne.symm))
      have hdiff2 : leftVecSmul (β - 1) (C - B) = leftVecSmul (t - s) u := by
        rw [leftVecSmul_sub, leftVecSmul_one, ← hCB_eq, leftVecSmul_sub, ← hCC'_vec, ← hBB'_vec]
        ext <;> dsimp <;> abel
      have hts : t = s := by
        by_contra hts_ne
        have hβ_ne : β - 1 ≠ 0 := by
          intro h0
          rw [h0, leftVecSmul_zero] at hdiff2
          rcases leftVecSmul_eq_zero_iff.mp hdiff2.symm with hts0 | hu0
          · exact hts_ne (sub_eq_zero.mp hts0)
          · exact hu hu0
        have hC_in_BB' : C ∈ lBB' := by
          rw [hlBB', mem_mkLine_iff]
          refine ⟨(β - 1)⁻¹ * ((t - s) * s⁻¹), ?_⟩
          have hts_u : leftVecSmul (t - s) u = leftVecSmul ((t - s) * s⁻¹) (B' - B) := by
            rw [hBB'_vec, ← leftVecSmul_mul, mul_assoc, inv_mul_cancel₀ hs, mul_one]
          have hCB_u : C - B = leftVecSmul ((β - 1)⁻¹ * ((t - s) * s⁻¹)) (B' - B) := by
            calc C - B = leftVecSmul (1 : K) (C - B) := (leftVecSmul_one _).symm
              _ = leftVecSmul ((β - 1)⁻¹ * (β - 1)) (C - B) := by
                rw [inv_mul_cancel₀ hβ_ne]
              _ = leftVecSmul (β - 1)⁻¹ (leftVecSmul (β - 1) (C - B)) := by
                rw [leftVecSmul_mul]
              _ = leftVecSmul ((β - 1)⁻¹ * ((t - s) * s⁻¹)) (B' - B) := by
                rw [hdiff2, hts_u, ← leftVecSmul_mul]
          exact eq_add_of_sub_eq' hCB_u
        exact h23 (hpar23.eq_of_mem hC_in_BB' hC_CC')
      have hβ1 : β = 1 := by
        rw [hts, sub_self, leftVecSmul_zero] at hdiff2
        exact sub_eq_zero.mp ((leftVecSmul_eq_zero_iff.mp hdiff2).resolve_right
          (sub_ne_zero.mpr hBC_ne.symm))
      refine parallel_mkLine_iff.mpr ⟨1, one_ne_zero, ?_⟩
      rw [leftVecSmul_one]
      have hCA : C' - A' = (C' - B') + (B' - A') := by abel
      rw [hCA, hCB_eq, hBA_eq, hα1, hβ1, leftVecSmul_one, leftVecSmul_one]
      abel
    · obtain ⟨uA, huA, hcAA'⟩ := carrier_eq_of_mem hO_AA'
      obtain ⟨uB, huB, hcBB'⟩ := carrier_eq_of_mem hO_BB'
      obtain ⟨uC, huC, hcCC'⟩ := carrier_eq_of_mem hO_CC'
      obtain ⟨a, ha⟩ := (hcAA' ▸ hA_AA' : A ∈ {r | ∃ c : K, r = O₀ + leftVecSmul c uA})
      obtain ⟨a', ha'⟩ := (hcAA' ▸ hA'_AA' : A' ∈ {r | ∃ c : K, r = O₀ + leftVecSmul c uA})
      obtain ⟨b, hb⟩ := (hcBB' ▸ hB_BB' : B ∈ {r | ∃ c : K, r = O₀ + leftVecSmul c uB})
      obtain ⟨b', hb'⟩ := (hcBB' ▸ hB'_BB' : B' ∈ {r | ∃ c : K, r = O₀ + leftVecSmul c uB})
      obtain ⟨c, hc⟩ := (hcCC' ▸ hC_CC' : C ∈ {r | ∃ c : K, r = O₀ + leftVecSmul c uC})
      obtain ⟨c', hc'⟩ := (hcCC' ▸ hC'_CC' : C' ∈ {r | ∃ c : K, r = O₀ + leftVecSmul c uC})
      have indep_pair : ∀ {u v : K × K} (hu : u ≠ 0) (hv : v ≠ 0),
          (∀ r : K, r ≠ 0 → v ≠ leftVecSmul r u) →
          ∀ {x y : K}, leftVecSmul x u = leftVecSmul y v → x = 0 ∧ y = 0 := by
        intro u v hu hv hno x y hxy
        by_cases hy : y = 0
        · subst hy; rw [leftVecSmul_zero] at hxy
          exact ⟨(leftVecSmul_eq_zero_iff.mp hxy).resolve_right hu, rfl⟩
        · exfalso; refine hno (y⁻¹ * x) (mul_ne_zero (inv_ne_zero hy) ?_) ?_
          · intro hx0; subst hx0; rw [leftVecSmul_zero] at hxy
            exact hy ((leftVecSmul_eq_zero_iff.mp hxy.symm).resolve_right hv)
          · rw [leftVecSmul_mul, hxy, ← leftVecSmul_mul, inv_mul_cancel₀ hy, leftVecSmul_one]
      have hnoAB : ∀ r : K, r ≠ 0 → uB ≠ leftVecSmul r uA := by
        intro r hr huv
        exact h12 (ext (hcAA'.trans ((congrArg LeftAffineLine.carrier
          (mkLine_eq_of_smul (hv₁ := huA) (hv₂ := huB) hr huv)).trans hcBB'.symm)))
      have hnoBC : ∀ r : K, r ≠ 0 → uC ≠ leftVecSmul r uB := by
        intro r hr huv
        exact h23 (ext (hcBB'.trans ((congrArg LeftAffineLine.carrier
          (mkLine_eq_of_smul (hv₁ := huB) (hv₂ := huC) hr huv)).trans hcCC'.symm)))
      have heq1 : leftVecSmul (a' - α * a) uA = leftVecSmul (b' - α * b) uB := by
        have h1 : B' - A' = leftVecSmul b' uB - leftVecSmul a' uA := by
          rw [hb', ha', add_sub_add_left_eq_sub]
        have h2 : leftVecSmul α (B - A) = leftVecSmul (α * b) uB - leftVecSmul (α * a) uA := by
          rw [hb, ha, add_sub_add_left_eq_sub, leftVecSmul_sub_right, ← leftVecSmul_mul,
            ← leftVecSmul_mul]
        rw [hBA_eq, h2] at h1
        rw [leftVecSmul_sub, leftVecSmul_sub]
        ext <;> [have hc1 := congrArg Prod.fst h1; have hc1 := congrArg Prod.snd h1] <;>
          dsimp [leftVecSmul] at hc1 ⊢
        · calc a' * uA.1 - (α * a) * uA.1 =
              (b' * uB.1 - (α * b) * uB.1) -
                ((b' * uB.1 - a' * uA.1) - ((α * b) * uB.1 - (α * a) * uA.1)) := by abel
            _ = b' * uB.1 - (α * b) * uB.1 := by rw [hc1, sub_self, sub_zero]
        · calc a' * uA.2 - (α * a) * uA.2 =
              (b' * uB.2 - (α * b) * uB.2) -
                ((b' * uB.2 - a' * uA.2) - ((α * b) * uB.2 - (α * a) * uA.2)) := by abel
            _ = b' * uB.2 - (α * b) * uB.2 := by rw [hc1, sub_self, sub_zero]
      have ha'b'1 := indep_pair huA huB hnoAB heq1
      have ha'eq : a' = α * a := sub_eq_zero.mp ha'b'1.1
      have hb'eq1 : b' = α * b := sub_eq_zero.mp ha'b'1.2
      have heq2 : leftVecSmul (b' - β * b) uB = leftVecSmul (c' - β * c) uC := by
        have h1 : C' - B' = leftVecSmul c' uC - leftVecSmul b' uB := by
          rw [hc', hb', add_sub_add_left_eq_sub]
        have h2 : leftVecSmul β (C - B) = leftVecSmul (β * c) uC - leftVecSmul (β * b) uB := by
          rw [hc, hb, add_sub_add_left_eq_sub, leftVecSmul_sub_right, ← leftVecSmul_mul,
            ← leftVecSmul_mul]
        rw [hCB_eq, h2] at h1
        rw [leftVecSmul_sub, leftVecSmul_sub]
        ext <;> [have hc1 := congrArg Prod.fst h1; have hc1 := congrArg Prod.snd h1] <;>
          dsimp [leftVecSmul] at hc1 ⊢
        · calc b' * uB.1 - (β * b) * uB.1 =
              (c' * uC.1 - (β * c) * uC.1) -
                ((c' * uC.1 - b' * uB.1) - ((β * c) * uC.1 - (β * b) * uB.1)) := by abel
            _ = c' * uC.1 - (β * c) * uC.1 := by rw [hc1, sub_self, sub_zero]
        · calc b' * uB.2 - (β * b) * uB.2 =
              (c' * uC.2 - (β * c) * uC.2) -
                ((c' * uC.2 - b' * uB.2) - ((β * c) * uC.2 - (β * b) * uB.2)) := by abel
            _ = c' * uC.2 - (β * c) * uC.2 := by rw [hc1, sub_self, sub_zero]
      have hb'c'2 := indep_pair huB huC hnoBC heq2
      have hb'eq2 : b' = β * b := sub_eq_zero.mp hb'c'2.1
      have hc'eq : c' = β * c := sub_eq_zero.mp hb'c'2.2
      have hb0 : b ≠ 0 := by
        intro hb0
        have hb'0 : b' = 0 := by rw [hb'eq1, hb0, mul_zero]
        have hb_eq : B = O₀ := by rw [hb, hb0, leftVecSmul_zero, add_zero]
        have hb'_eq : B' = O₀ := by rw [hb', hb'0, leftVecSmul_zero, add_zero]
        exact hB_ne_B' (hb_eq.trans hb'_eq.symm)
      have hαβ : α = β := mul_right_cancel₀ hb0 (hb'eq1.symm.trans hb'eq2)
      refine parallel_mkLine_iff.mpr ⟨α, hα, ?_⟩
      have hCA' : C' - A' = leftVecSmul c' uC - leftVecSmul a' uA := by
        rw [hc', ha', add_sub_add_left_eq_sub]
      have hCA : C - A = leftVecSmul c uC - leftVecSmul a uA := by
        rw [hc, ha, add_sub_add_left_eq_sub]
      rw [hCA', hCA, hc'eq, ha'eq, ← hαβ, leftVecSmul_sub_right, ← leftVecSmul_mul,
        ← leftVecSmul_mul]

end LeftAffineLine

/-- Concrete non-commutative Desarguesian affine plane over the real quaternions `Quaternion ℝ`. -/
theorem quaternionReal_affinePlane :
    AffinePlane (Quaternion ℝ × Quaternion ℝ) (LeftAffineLine (Quaternion ℝ)) :=
  inferInstance

/-- The coordinate affine plane over `Quaternion ℝ` satisfies Desargues' Axiom. -/
theorem quaternionReal_isDesarguesian :
    IsDesarguesian (Quaternion ℝ × Quaternion ℝ) (LeftAffineLine (Quaternion ℝ)) :=
  inferInstance

/-- Non-commutativity witness for `Quaternion ℝ`, confirming that `quaternionReal_affinePlane`
instantiates a strictly non-Pappian Desarguesian affine plane. -/
theorem quaternionReal_not_comm :
    (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ ≠ ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := by
  intro h
  have h1 := congrArg QuaternionAlgebra.imK h
  simp at h1
  linarith

end CoordinateDivisionRingPlane

end Papers.arxiv_2211_16055
