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

public import Mathlib.Algebra.Ring.Equiv
public import Papers.arxiv_2209_02636.LineSkewField

/-!
# Skew-Field Isomorphisms Induced by Collineations, Dilatations, Translations, and Projections

Induced skew-field isomorphisms (`RingEquiv`) between coordinatizing lines `LinePoint L hOI` of
Desargues affine planes under incidence isomorphisms, collineations, dilatations, translations,
and parallel projections.

## Main declarations

- `Papers.«arxiv-2209.02636».isoRingEquiv`:
  any plane isomorphism `φ : Configuration.Iso P₁ L₁ P₂ L₂` induces a `RingEquiv`
  `LinePoint L₁ hOI ≃+* LinePoint L₂ hO'I'`.
- `Papers.«arxiv-2209.02636».collineationRingEquiv`:
  any collineation (in particular, any dilatation or translation) induces a skew-field
  isomorphism `LinePoint L hOI ≃+* LinePoint L hφOI`.
- `Papers.«arxiv-2209.02636».parallelProjRingEquiv`:
  skew-field isomorphism induced by parallel projection between two lines of a Desargues affine
  plane.

## Source correspondence

- `ZakaPeters-ratio-transforms-R13-04Sept.2022.tex` (`arXiv:2209.02636v1`), Section 1 & Section 3:
  - Collineation / dilatation / translation induced skew-field isomorphisms
    (lines 232–244, 733–742, 831–845): `collineationRingEquiv`.
  - Parallel projection induced skew-field isomorphism (lines 702–723, 857–942):
    `parallelProjRingEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02636

open Configuration

section IsoSkewField

private lemma iso_parallel_iff {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂]
    (φ : Iso P₁ L₁ P₂ L₂) (l m : L₁) :
    Parallel P₁ l m ↔ Parallel P₂ (φ.lineEquiv l) (φ.lineEquiv m) := by
  simp only [parallel_iff]
  constructor
  · rintro (rfl | hdisj)
    · exact Or.inl rfl
    · right
      intro p₂ ⟨hp₂l, hp₂m⟩
      exact hdisj (φ.pointEquiv.symm p₂)
        ⟨φ.mem_lineEquiv_iff.mp hp₂l, φ.mem_lineEquiv_iff.mp hp₂m⟩
  · rintro (heq | hdisj)
    · exact Or.inl (φ.lineEquiv.injective heq)
    · right
      intro p₁ ⟨hp₁l, hp₁m⟩
      exact hdisj (φ.pointEquiv p₁) ⟨φ.mem_iff.mpr hp₁l, φ.mem_iff.mpr hp₁m⟩

private def conjCollineation {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂]
    (φ : Iso P₁ L₁ P₂ L₂) (g : Collineation P₁ L₁) : Collineation P₂ L₂ :=
  let iso := φ.symm.trans (g.toIso.trans φ)
  ⟨iso.pointEquiv, iso.lineEquiv, iso.mem_iff⟩

private lemma isDilatation_conjCollineation {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂]
    (φ : Iso P₁ L₁ P₂ L₂) {g : Collineation P₁ L₁} (hg : IsDilatation g) :
    IsDilatation (conjCollineation φ g) := by
  intro l₂
  have h := (iso_parallel_iff φ (g.lineEquiv (φ.lineEquiv.symm l₂)) (φ.lineEquiv.symm l₂)).mp
    (hg (φ.lineEquiv.symm l₂))
  simpa [conjCollineation] using h

private lemma isTranslation_conjCollineation {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [Membership P₂ L₂]
    (φ : Iso P₁ L₁ P₂ L₂) {g : Collineation P₁ L₁} (hg : IsTranslation g) :
    IsTranslation (conjCollineation φ g) := by
  refine ⟨isDilatation_conjCollineation φ hg.1, ?_⟩
  rcases hg.2 with rfl | hfree
  · left
    ext x <;> simp [conjCollineation]
  · right
    intro p₂ hp₂
    apply hfree (φ.pointEquiv.symm p₂)
    apply φ.pointEquiv.injective
    simpa [conjCollineation] using hp₂

lemma iso_joinLine {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [AffinePlane P₁ L₁] [Membership P₂ L₂] [AffinePlane P₂ L₂]
    (φ : Iso P₁ L₁ P₂ L₂) {O I : P₁} (hOI : O ≠ I) :
    φ.lineEquiv (joinLine L₁ hOI) =
      joinLine L₂ (show φ.pointEquiv O ≠ φ.pointEquiv I from
        fun e ↦ hOI (φ.pointEquiv.injective e)) :=
  joinLine_unique _ (φ.mem_iff.mpr (left_mem_joinLine hOI))
    (φ.mem_iff.mpr (right_mem_joinLine hOI))

/-- Any plane isomorphism `φ : Iso P₁ L₁ P₂ L₂` between Desargues affine planes induces a
skew-field isomorphism (`RingEquiv`) between `LinePoint L₁ hOI` and `LinePoint L₂ hO'I'`. -/
noncomputable def isoRingEquiv {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [IsDesarguesAffinePlane P₁ L₁]
    [Membership P₂ L₂] [IsDesarguesAffinePlane P₂ L₂]
    (φ : Iso P₁ L₁ P₂ L₂) {O I : P₁} (hOI : O ≠ I) :
    LinePoint L₁ hOI ≃+*
      LinePoint L₂ (show φ.pointEquiv O ≠ φ.pointEquiv I from
        fun e ↦ hOI (φ.pointEquiv.injective e)) where
  toFun X := ⟨φ.pointEquiv X.1, iso_joinLine φ hOI ▸ φ.mem_iff.mpr X.2⟩
  invFun Y := ⟨φ.pointEquiv.symm Y.1, by
    have hm : φ.pointEquiv.symm Y.1 ∈ φ.lineEquiv.symm
        (joinLine L₂ (show φ.pointEquiv O ≠ φ.pointEquiv I from
          fun e ↦ hOI (φ.pointEquiv.injective e))) :=
      φ.pointEquiv_mem_iff.mp (by simpa using Y.2)
    have hl : φ.lineEquiv.symm
        (joinLine L₂ (show φ.pointEquiv O ≠ φ.pointEquiv I from
          fun e ↦ hOI (φ.pointEquiv.injective e))) = joinLine L₁ hOI :=
      φ.lineEquiv.symm_apply_eq.mpr (iso_joinLine φ hOI).symm
    exact hl ▸ hm⟩
  left_inv X := Subtype.ext (φ.pointEquiv.symm_apply_apply X.1)
  right_inv Y := Subtype.ext (φ.pointEquiv.apply_symm_apply Y.1)
  map_mul' A B := by
    simp only [mul_eq_lineMul]
    ext
    dsimp only
    by_cases hOA : O = A.1
    · have hA0 : A = zeroPoint L₁ hOI := Subtype.ext (hOA.symm.trans (zeroPoint_val L₁ hOI).symm)
      have hφA0 : (⟨φ.pointEquiv A.1, iso_joinLine φ hOI ▸ φ.mem_iff.mpr A.2⟩ :
          LinePoint L₂ (show φ.pointEquiv O ≠ φ.pointEquiv I from
            fun e ↦ hOI (φ.pointEquiv.injective e))) = zeroPoint L₂ _ :=
        Subtype.ext ((congrArg φ.pointEquiv hOA.symm).trans (zeroPoint_val L₂ _).symm)
      have h0L : (lineMul L₁ hOI A B).1 = O := by
        rw [hA0, lineMul_zero_left, zeroPoint_val]
      have h0R : (lineMul L₂
          (show φ.pointEquiv O ≠ φ.pointEquiv I from fun e ↦ hOI (φ.pointEquiv.injective e))
          ⟨φ.pointEquiv A.1, iso_joinLine φ hOI ▸ φ.mem_iff.mpr A.2⟩
          ⟨φ.pointEquiv B.1, iso_joinLine φ hOI ▸ φ.mem_iff.mpr B.2⟩).1 = φ.pointEquiv O := by
        rw [hφA0, lineMul_zero_left, zeroPoint_val]
      rw [h0L, h0R]
    have hφOA : φ.pointEquiv O ≠ φ.pointEquiv A.1 := fun e ↦ hOA (φ.pointEquiv.injective e)
    rw [lineMul_of_ne_zero_val (L := L₁) hOI hOA B,
      lineMul_of_ne_zero_val (L := L₂) _ hφOA ⟨φ.pointEquiv B.1, _⟩]
    set δ₁ := centralDilatation (L := L₁) hOI hOA A.2
    have hδ₂ : centralDilatation (L := L₂)
        (show φ.pointEquiv O ≠ φ.pointEquiv I from fun e ↦ hOI (φ.pointEquiv.injective e))
        hφOA (iso_joinLine φ hOI ▸ φ.mem_iff.mpr A.2) = conjCollineation φ δ₁ := by
      refine (existsUnique_centralDilatation (L := L₂)
        (show φ.pointEquiv O ≠ φ.pointEquiv I from fun e ↦ hOI (φ.pointEquiv.injective e))
        hφOA (iso_joinLine φ hOI ▸ φ.mem_iff.mpr A.2)).unique
        (existsUnique_centralDilatation (L := L₂)
          (show φ.pointEquiv O ≠ φ.pointEquiv I from fun e ↦ hOI (φ.pointEquiv.injective e))
          hφOA (iso_joinLine φ hOI ▸ φ.mem_iff.mpr A.2)).choose_spec.1 ?_
      refine ⟨isDilatation_conjCollineation φ (isDilatation_centralDilatation hOI hOA A.2), ?_, ?_⟩
      · simp [conjCollineation, δ₁, centralDilatation_apply_origin]
      · simp [conjCollineation, δ₁, centralDilatation_apply_unit]
    rw [hδ₂]
    simp [conjCollineation]
  map_add' A B := by
    simp only [add_eq_lineAdd]
    ext
    simp only [lineAdd_val]
    set τ₁ := translationBetween (L := L₁) O A.1
    have hτ₂ : translationBetween (L := L₂) (φ.pointEquiv O) (φ.pointEquiv A.1) =
        conjCollineation φ τ₁ := by
      refine (existsUnique_translation (L := L₂) (φ.pointEquiv O) (φ.pointEquiv A.1)).unique
        (existsUnique_translation (L := L₂) (φ.pointEquiv O) (φ.pointEquiv A.1)).choose_spec.1 ?_
      refine ⟨isTranslation_conjCollineation φ (isTranslation_translationBetween O A.1), ?_⟩
      simp [conjCollineation, τ₁, translationBetween_apply]
    rw [hτ₂]
    simp [conjCollineation]

/-- Evaluation of `isoRingEquiv` on underlying points. -/
@[simp] lemma isoRingEquiv_apply_val {P₁ L₁ P₂ L₂ : Type*}
    [Membership P₁ L₁] [IsDesarguesAffinePlane P₁ L₁]
    [Membership P₂ L₂] [IsDesarguesAffinePlane P₂ L₂]
    (φ : Iso P₁ L₁ P₂ L₂) {O I : P₁} (hOI : O ≠ I) (X : LinePoint L₁ hOI) :
    (isoRingEquiv φ hOI X).1 = φ.pointEquiv X.1 := rfl

/-- Any collineation `φ` of a Desargues affine plane induces a skew-field isomorphism between
`LinePoint L hOI` and `LinePoint L hφOI`. -/
noncomputable def collineationRingEquiv {P L : Type*}
    [Membership P L] [IsDesarguesAffinePlane P L]
    (φ : Collineation P L) {O I : P} (hOI : O ≠ I) :
    LinePoint L hOI ≃+*
      LinePoint L (show φ.pointEquiv O ≠ φ.pointEquiv I from
        fun e ↦ hOI (φ.pointEquiv.injective e)) :=
  isoRingEquiv φ.toIso hOI

/-- Evaluation of `collineationRingEquiv` on underlying points. -/
@[simp] lemma collineationRingEquiv_apply_val {P L : Type*}
    [Membership P L] [IsDesarguesAffinePlane P L]
    (φ : Collineation P L) {O I : P} (hOI : O ≠ I) (X : LinePoint L hOI) :
    (collineationRingEquiv φ hOI X).1 = φ.pointEquiv X.1 := rfl

private lemma dilatation_mem_joinLine_of_fix {P L : Type*}
    [Membership P L] [IsDesarguesAffinePlane P L]
    {δ : Collineation P L} (hδ : IsDilatation δ)
    {O I p : P} (hOI : O ≠ I) (hδO : δ.pointEquiv O = O) (hp : p ∈ joinLine L hOI) :
    δ.pointEquiv p ∈ joinLine L hOI := by
  have hm := δ.mem_iff.mpr hp
  rwa [hδ.lineEquiv_joinLine_eq_of_fix_left hOI hδO] at hm

private lemma parallelProj_fixed_origin_comm_dilatation {P L : Type*}
    [Membership P L] [IsDesarguesAffinePlane P L]
    {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {O I : P} (hOI : O ≠ I) (hO₁ : O ∈ l₁) (hI₁ : I ∈ l₁) (hO₂ : O ∈ l₂)
    {A : LinePoint L hOI} (hOA : O ≠ A.1) (B : LinePoint L hOI) :
    let π := parallelProjEquiv hd₁ hd₂
    have hl₁ : joinLine L hOI = l₁ := eq_joinLine_of_mem hOI hO₁ hI₁
    let I' : P := (π ⟨I, hI₁⟩).1
    have hOI' : O ≠ I' := fun e ↦ hOI (by
      have hO_eq : (π ⟨O, hO₁⟩ : {p : P // p ∈ l₂}) = ⟨O, hO₂⟩ :=
        ((eq_parallelProjMap_iff hd₂).mpr (mem_parallelThrough O d)).symm
      exact congrArg Subtype.val (π.injective (hO_eq.trans (Subtype.ext e))))
    have hl₂ : joinLine L hOI' = l₂ := eq_joinLine_of_mem hOI' hO₂ (π ⟨I, hI₁⟩).2
    let mapPt : LinePoint L hOI → LinePoint L hOI' :=
      fun X ↦ ⟨(π ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩).1,
        mem_joinLine_of_eq L hOI' hl₂ (π ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩).2⟩
    mapPt (lineMul L hOI A B) = lineMul L hOI' (mapPt A) (mapPt B) := by
  intro π hl₁ I' hOI' hl₂ mapPt
  ext
  have hO'A : O ≠ (mapPt A).1 := fun e ↦ hOA (by
    have hO_eq : (π ⟨O, hO₁⟩ : {p : P // p ∈ l₂}) = ⟨O, hO₂⟩ :=
      ((eq_parallelProjMap_iff hd₂).mpr (mem_parallelThrough O d)).symm
    exact congrArg Subtype.val (π.injective (hO_eq.trans (Subtype.ext e))))
  set δ := centralDilatation (L := L) hOI hOA A.2
  have hδ : IsDilatation δ := isDilatation_centralDilatation hOI hOA A.2
  have hδO : δ.pointEquiv O = O := centralDilatation_apply_origin hOI hOA A.2
  have hδI : δ.pointEquiv I = A.1 := centralDilatation_apply_unit hOI hOA A.2
  have hδ_l₂ : δ.lineEquiv l₂ = l₂ := by
    have hm := δ.mem_iff.mpr hO₂
    rw [hδO] at hm
    exact (hδ l₂).eq_of_mem hm hO₂
  have hδ_comm : ∀ X : LinePoint L hOI,
      (mapPt ⟨δ.pointEquiv X.1, dilatation_mem_joinLine_of_fix hδ hOI hδO X.2⟩).1 =
        δ.pointEquiv (mapPt X).1 := by
    intro X
    have hX_dir : (mapPt X).1 ∈ parallelThrough X.1 d :=
      mem_parallelThrough_parallelProjEquiv hd₁ hd₂ ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩
    have hδ_par : δ.lineEquiv (parallelThrough X.1 d) = parallelThrough (δ.pointEquiv X.1) d :=
      (eq_parallelThrough_iff (L := L)).mpr
        ⟨δ.mem_iff.mpr (mem_parallelThrough X.1 d),
         (directionOf_eq_iff.mpr (hδ (parallelThrough X.1 d))).trans
           (directionOf_parallelThrough X.1 d)⟩
    have hmem₁ : δ.pointEquiv (mapPt X).1 ∈ parallelThrough (δ.pointEquiv X.1) d :=
      hδ_par ▸ δ.mem_iff.mpr hX_dir
    have hmem₂ : δ.pointEquiv (mapPt X).1 ∈ l₂ := by
      have hm := δ.mem_iff.mpr (mem_line_of_joinLine_eq L hOI' hl₂ (mapPt X).2)
      rwa [hδ_l₂] at hm
    have hπ : (⟨δ.pointEquiv (mapPt X).1, hmem₂⟩ : {p : P // p ∈ l₂}) =
        π ⟨δ.pointEquiv X.1,
          mem_line_of_joinLine_eq L hOI hl₁
            (dilatation_mem_joinLine_of_fix hδ hOI hδO X.2)⟩ :=
      (eq_parallelProjMap_iff hd₂).mpr hmem₁
    exact (congrArg (Subtype.val : {p : P // p ∈ l₂} → P) hπ).symm
  have hδ_eq : centralDilatation (L := L) hOI' hO'A (mapPt A).2 = δ := by
    refine (existsUnique_centralDilatation (L := L) hOI' hO'A (mapPt A).2).unique
      (existsUnique_centralDilatation (L := L) hOI' hO'A (mapPt A).2).choose_spec.1 ?_
    refine ⟨hδ, hδO, ?_⟩
    have hI_eq := hδ_comm (unitPoint L hOI)
    simp only [unitPoint_val] at hI_eq
    have hδI_pt : (⟨δ.pointEquiv I, dilatation_mem_joinLine_of_fix hδ hOI hδO
        (right_mem_joinLine hOI)⟩ : LinePoint L hOI) = A :=
      Subtype.ext hδI
    rw [hδI_pt] at hI_eq
    exact hI_eq.symm
  rw [lineMul_of_ne_zero_val (L := L) hOI' hO'A (mapPt B), hδ_eq, ← hδ_comm B]
  exact congrArg (fun X : LinePoint L hOI ↦ (mapPt X).1)
    (Subtype.ext (lineMul_of_ne_zero_val (L := L) hOI hOA B))

/-- **Parallel Projection Skew-Field Isomorphism** (Section 3, lines 768–795):
parallel projection between two lines `l₁` and `l₂` along direction `d` induces a skew-field
isomorphism (`RingEquiv`) between `LinePoint L hOI` and `LinePoint L hO'I'`. -/
noncomputable def parallelProjRingEquiv {P L : Type*}
    [Membership P L] [IsDesarguesAffinePlane P L]
    {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {O I : P} (hOI : O ≠ I) (hO : O ∈ l₁) (hI : I ∈ l₁) :
    let π := parallelProjEquiv hd₁ hd₂
    LinePoint L hOI ≃+*
      LinePoint L (show (π ⟨O, hO⟩).1 ≠ (π ⟨I, hI⟩).1 from
        fun e ↦ hOI (congrArg Subtype.val (π.injective (Subtype.ext e)))) where
  toFun X :=
    let π := parallelProjEquiv hd₁ hd₂
    have hl₁ : joinLine L hOI = l₁ := eq_joinLine_of_mem hOI hO hI
    have hO'I' : (π ⟨O, hO⟩).1 ≠ (π ⟨I, hI⟩).1 :=
      fun e ↦ hOI (congrArg Subtype.val (π.injective (Subtype.ext e)))
    have hl₂ : joinLine L hO'I' = l₂ :=
      eq_joinLine_of_mem hO'I' (π ⟨O, hO⟩).2 (π ⟨I, hI⟩).2
    ⟨(π ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩).1,
      mem_joinLine_of_eq L hO'I' hl₂ (π ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩).2⟩
  invFun Y :=
    let π := parallelProjEquiv hd₁ hd₂
    have hl₁ : joinLine L hOI = l₁ := eq_joinLine_of_mem hOI hO hI
    have hO'I' : (π ⟨O, hO⟩).1 ≠ (π ⟨I, hI⟩).1 :=
      fun e ↦ hOI (congrArg Subtype.val (π.injective (Subtype.ext e)))
    have hl₂ : joinLine L hO'I' = l₂ :=
      eq_joinLine_of_mem hO'I' (π ⟨O, hO⟩).2 (π ⟨I, hI⟩).2
    ⟨(π.symm ⟨Y.1, mem_line_of_joinLine_eq L hO'I' hl₂ Y.2⟩).1,
      mem_joinLine_of_eq L hOI hl₁ (π.symm ⟨Y.1, mem_line_of_joinLine_eq L hO'I' hl₂ Y.2⟩).2⟩
  left_inv X := by
    dsimp only
    ext
    exact congrArg (Subtype.val : {p : P // p ∈ l₁} → P)
      ((parallelProjEquiv hd₁ hd₂).symm_apply_apply
        ⟨X.1, mem_line_of_joinLine_eq L hOI (eq_joinLine_of_mem hOI hO hI) X.2⟩)
  right_inv Y := by
    dsimp only
    ext
    let π := parallelProjEquiv hd₁ hd₂
    exact congrArg (Subtype.val : {p : P // p ∈ l₂} → P)
      (π.apply_symm_apply
        ⟨Y.1, mem_line_of_joinLine_eq L
          (show (π ⟨O, hO⟩).1 ≠ (π ⟨I, hI⟩).1 from
            fun e ↦ hOI (congrArg Subtype.val (π.injective (Subtype.ext e))))
          (eq_joinLine_of_mem _ (π ⟨O, hO⟩).2 (π ⟨I, hI⟩).2) Y.2⟩)
  map_mul' A B := by
    simp only [mul_eq_lineMul]
    set π := parallelProjEquiv hd₁ hd₂
    have hl₁ : joinLine L hOI = l₁ := eq_joinLine_of_mem hOI hO hI
    set O' : P := (π ⟨O, hO⟩).1
    set I' : P := (π ⟨I, hI⟩).1
    have hO'I' : O' ≠ I' :=
      fun e ↦ hOI (congrArg Subtype.val (π.injective (Subtype.ext e)))
    have hl₂ : joinLine L hO'I' = l₂ :=
      eq_joinLine_of_mem hO'I' (π ⟨O, hO⟩).2 (π ⟨I, hI⟩).2
    by_cases hOA : O = A.1
    · ext
      dsimp only
      have hA0 : A = zeroPoint L hOI := Subtype.ext (hOA.symm.trans (zeroPoint_val L hOI).symm)
      have hmapA0 : (⟨(π ⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩).1,
          mem_joinLine_of_eq L hO'I' hl₂ (π ⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩).2⟩ :
          LinePoint L hO'I') = zeroPoint L hO'I' := by
        ext
        have hsub : (⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩ : {p : P // p ∈ l₁}) =
            ⟨O, hO⟩ := Subtype.ext hOA.symm
        exact (congrArg (fun x ↦ (π x).1) hsub).trans (zeroPoint_val L hO'I').symm
      have h0L : (π ⟨(lineMul L hOI A B).1,
          mem_line_of_joinLine_eq L hOI hl₁ (lineMul L hOI A B).2⟩).1 = O' := by
        have hsub : (⟨(lineMul L hOI A B).1,
            mem_line_of_joinLine_eq L hOI hl₁ (lineMul L hOI A B).2⟩ : {p : P // p ∈ l₁}) =
            ⟨O, hO⟩ := by
          ext
          rw [hA0, lineMul_zero_left, zeroPoint_val]
        exact congrArg (fun x ↦ (π x).1) hsub
      have h0R : (lineMul L hO'I'
          ⟨(π ⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩).1,
            mem_joinLine_of_eq L hO'I' hl₂ (π ⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩).2⟩
          ⟨(π ⟨B.1, mem_line_of_joinLine_eq L hOI hl₁ B.2⟩).1,
            mem_joinLine_of_eq L hO'I' hl₂ (π ⟨B.1, mem_line_of_joinLine_eq L hOI hl₁ B.2⟩).2⟩).1 =
          O' := by
        rw [hmapA0, lineMul_zero_left, zeroPoint_val]
      rw [h0L, h0R]
    set τ := translationBetween (L := L) O O'
    have hτ : IsTranslation τ := isTranslation_translationBetween O O'
    have hτO : τ.pointEquiv O = O' := translationBetween_apply O O'
    have hO_dir : O' ∈ parallelThrough O d :=
      mem_parallelThrough_parallelProjEquiv hd₁ hd₂ ⟨O, hO⟩
    set l₁' := τ.lineEquiv l₁
    have hl₁'_par : Parallel P l₁' l₁ := hτ.1 l₁
    have hd₁' : d ≠ directionOf P l₁' := by
      rwa [directionOf_eq_iff.mpr hl₁'_par]
    have hO'_l₁' : O' ∈ l₁' := hτO ▸ τ.mem_iff.mpr hO
    have hI''_l₁' : τ.pointEquiv I ∈ l₁' := τ.mem_iff.mpr hI
    let e₁ := collineationRingEquiv τ hOI
    set I'' := τ.pointEquiv I
    have hO'I'' : O' ≠ I'' := fun e ↦ hOI (τ.pointEquiv.injective (hτO.trans e))
    let π' := parallelProjEquiv hd₁' hd₂
    have hπ_factor : ∀ X : LinePoint L hOI,
        (π ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩ : {p : P // p ∈ l₂}) =
          π' ⟨τ.pointEquiv X.1, τ.mem_iff.mpr (mem_line_of_joinLine_eq L hOI hl₁ X.2)⟩ := by
      intro X
      have hX_dir : (π ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩).1 ∈ parallelThrough X.1 d :=
        mem_parallelThrough_parallelProjEquiv hd₁ hd₂ ⟨X.1, mem_line_of_joinLine_eq L hOI hl₁ X.2⟩
      have hτX_dir : τ.pointEquiv X.1 ∈ parallelThrough X.1 d :=
        translationBetween_mem_parallelThrough L hO_dir X.1
      have hpar_eq : parallelThrough X.1 d = parallelThrough (τ.pointEquiv X.1) d :=
        (eq_parallelThrough_iff (L := L)).mpr
          ⟨hτX_dir, directionOf_parallelThrough (L := L) X.1 d⟩
      exact (eq_parallelProjMap_iff hd₂).mpr (hpar_eq ▸ hX_dir)
    have hI'_eq : (π' ⟨I'', hI''_l₁'⟩).1 = I' := by
      have h := congrArg (Subtype.val : {p : P // p ∈ l₂} → P) (hπ_factor (unitPoint L hOI))
      simp only [unitPoint_val] at h
      exact h.symm
    have hτOA : O' ≠ τ.pointEquiv A.1 := fun e ↦ hOA (τ.pointEquiv.injective (hτO.trans e))
    have hstep1 := map_mul e₁ A B
    simp only [mul_eq_lineMul] at hstep1
    have hτOI : τ.pointEquiv O ≠ τ.pointEquiv I := fun e ↦ hOI (τ.pointEquiv.injective e)
    have hfix_join : joinLine L hO'I'' = joinLine L hτOI := by
      refine eq_joinLine_of_mem hO'I'' ?_ (right_mem_joinLine _)
      rw [← hτO]; exact left_mem_joinLine _
    let A'' : LinePoint L hO'I'' := ⟨τ.pointEquiv A.1, hfix_join ▸ (e₁ A).2⟩
    let B'' : LinePoint L hO'I'' := ⟨τ.pointEquiv B.1, hfix_join ▸ (e₁ B).2⟩
    have hstep2 := parallelProj_fixed_origin_comm_dilatation hd₁' hd₂ hO'I'' hO'_l₁' hI''_l₁'
      (π ⟨O, hO⟩).2 (A := A'') hτOA B''
    ext
    have hL := congrArg (Subtype.val : {p : P // p ∈ l₂} → P) (hπ_factor (lineMul L hOI A B))
    have hA := congrArg (Subtype.val : {p : P // p ∈ l₂} → P) (hπ_factor A)
    have hB := congrArg (Subtype.val : {p : P // p ∈ l₂} → P) (hπ_factor B)
    have he₁_mul : τ.pointEquiv (lineMul L hOI A B).1 = (lineMul L hO'I'' A'' B'').1 := by
      have h1 := congrArg Subtype.val hstep1
      dsimp only [e₁, collineationRingEquiv, isoRingEquiv,
        RingEquiv.coe_mk, Equiv.coe_fn_mk] at h1
      have hτOA' : τ.pointEquiv O ≠ τ.pointEquiv A.1 := fun e ↦ hOA (τ.pointEquiv.injective e)
      rw [lineMul_of_ne_zero_val (L := L) hτOI hτOA' _] at h1
      rw [lineMul_of_ne_zero_val (L := L) hO'I'' hτOA B'']
      have hδ_eq : centralDilatation (L := L) hO'I'' hτOA A''.2 =
          centralDilatation (L := L) hτOI hτOA' (e₁ A).2 := by
        refine (existsUnique_centralDilatation (L := L) hO'I'' hτOA A''.2).unique
          (existsUnique_centralDilatation (L := L) hO'I'' hτOA A''.2).choose_spec.1 ?_
        refine ⟨isDilatation_centralDilatation _ _ _, ?_,
          centralDilatation_apply_unit hτOI hτOA' (e₁ A).2⟩
        rw [← hτO]
        exact centralDilatation_apply_origin hτOI hτOA' (e₁ A).2
      rw [hδ_eq]
      exact h1
    have hstep2' := congrArg Subtype.val hstep2
    dsimp only at hstep2'
    have hπ'_eq : (π' ⟨τ.pointEquiv (lineMul L hOI A B).1,
        τ.mem_iff.mpr (mem_line_of_joinLine_eq L hOI hl₁ (lineMul L hOI A B).2)⟩).1 =
        (π' ⟨(lineMul L hO'I'' A'' B'').1,
          mem_line_of_joinLine_eq L hO'I'' (eq_joinLine_of_mem hO'I'' hO'_l₁' hI''_l₁')
            (lineMul L hO'I'' A'' B'').2⟩).1 :=
      congrArg (fun x : {p : P // p ∈ l₁'} ↦ (π' x).1) (Subtype.ext he₁_mul)
    change (π ⟨(lineMul L hOI A B).1, _⟩).1 = (lineMul L hO'I' _ _).1
    rw [hL, hπ'_eq, hstep2']
    have hOI'_alt : O' ≠ (π' ⟨I'', hI''_l₁'⟩).1 := fun e ↦ hO'I' (hI'_eq ▸ e)
    have hO'A : O' ≠ (π ⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩).1 := fun e ↦
      hOA (congrArg Subtype.val (π.injective (Subtype.ext e)))
    have hO'A_alt : O' ≠ (π' ⟨A''.1, mem_line_of_joinLine_eq L hO'I''
        (eq_joinLine_of_mem hO'I'' hO'_l₁' hI''_l₁') A''.2⟩).1 :=
      fun e ↦ hO'A (e.trans hA.symm)
    have hA_mem : (π ⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩).1 ∈ joinLine L hO'I' :=
      mem_joinLine_of_eq L hO'I' hl₂ (π ⟨A.1, mem_line_of_joinLine_eq L hOI hl₁ A.2⟩).2
    have hA''_mem : (π' ⟨A''.1, mem_line_of_joinLine_eq L hO'I''
        (eq_joinLine_of_mem hO'I'' hO'_l₁' hI''_l₁') A''.2⟩).1 ∈ joinLine L hOI'_alt :=
      mem_joinLine_of_eq L hOI'_alt
        (eq_joinLine_of_mem hOI'_alt (π ⟨O, hO⟩).2 (π' ⟨I'', hI''_l₁'⟩).2)
        (π' ⟨A''.1, mem_line_of_joinLine_eq L hO'I''
          (eq_joinLine_of_mem hO'I'' hO'_l₁' hI''_l₁') A''.2⟩).2
    rw [lineMul_of_ne_zero_val (L := L) hOI'_alt hO'A_alt _,
      lineMul_of_ne_zero_val (L := L) hO'I' hO'A _]
    have hδ2_eq : centralDilatation (L := L) hOI'_alt hO'A_alt hA''_mem =
        centralDilatation (L := L) hO'I' hO'A hA_mem := by
      refine (existsUnique_centralDilatation (L := L) hOI'_alt hO'A_alt hA''_mem).unique
        (existsUnique_centralDilatation (L := L) hOI'_alt hO'A_alt hA''_mem).choose_spec.1 ?_
      refine ⟨isDilatation_centralDilatation hO'I' hO'A hA_mem,
        centralDilatation_apply_origin hO'I' hO'A hA_mem,
        ((congrArg (centralDilatation hO'I' hO'A hA_mem).pointEquiv hI'_eq).trans
          (centralDilatation_apply_unit hO'I' hO'A hA_mem)).trans hA⟩
    rw [hδ2_eq, hB]
  map_add' A B := by
    simp only [add_eq_lineAdd]
    exact parallelProj_preserves_lineAdd L hd₁ hd₂ hOI hO hI A B

/-- Evaluation of `parallelProjRingEquiv` on underlying points. -/
@[simp] lemma parallelProjRingEquiv_apply_val {P L : Type*}
    [Membership P L] [IsDesarguesAffinePlane P L]
    {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {O I : P} (hOI : O ≠ I) (hO : O ∈ l₁) (hI : I ∈ l₁) (X : LinePoint L hOI) :
    (parallelProjRingEquiv hd₁ hd₂ hOI hO hI X).1 =
      (parallelProjEquiv hd₁ hd₂
        ⟨X.1, mem_line_of_joinLine_eq L hOI (eq_joinLine_of_mem hOI hO hI) X.2⟩).1 := by
  dsimp only [parallelProjRingEquiv]
  rfl

end IsoSkewField

end Papers.arxiv_2209_02636

end
