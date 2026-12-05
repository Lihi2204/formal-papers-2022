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

public import Papers.arxiv_2211_16055.LineOperations

/-!
# Collineations, Translations, Dilatations, and Parallel Projections on Line Frames

Formalization of the morphism and functoriality properties of Section 1.2 of Zaka and Peters
(`arXiv:2211.16055v2`) in a Desarguesian affine plane `(P, L)`, under standard Lean axioms:

- **Frame Transport (`LineFrame.map`, `LineCoord.mapIso`)**: Transport of a `LineFrame` and its
  coordinate points along any `Configuration.Iso` (in particular, any `Collineation`), preserving
  `0`, `1`, geometric addition, geometric multiplication, negation, and inversion.
- **Explicit Formulas for Translations and Dilatations**: When a translation `φ` preserves `F.line`,
  `φ(X) = φ(O) + X`; when a dilatation `δ` preserves `F.line` and fixes `O`, `δ(X) = δ(I) * X`.
- **Parallel Projection (`parallelProjPoint`, `parallelProjCoord`)**: Definition and bijectivity
  of parallel projection `P_P : l₁ → l₂` between two lines along a non-parallel direction `d`,
  together with preservation of `0`, `1`, geometric addition, and geometric multiplication.
-/

@[expose] public section

namespace Papers.arxiv_2211_16055

open Configuration

section IsoFunctoriality

variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂]

/-- Image of a `LineFrame` under an incidence isomorphism `e : Iso P₁ L₁ P₂ L₂`. -/
def LineFrame.map (e : Iso P₁ L₁ P₂ L₂) (F : LineFrame P₁ L₁) : LineFrame P₂ L₂ where
  line := e.lineEquiv F.line
  origin := e.pointEquiv F.origin
  unit := e.pointEquiv F.unit
  origin_mem := e.mem_iff.mpr F.origin_mem
  unit_mem := e.mem_iff.mpr F.unit_mem
  origin_ne_unit := e.pointEquiv.injective.ne F.origin_ne_unit

/-- Bijection `LineCoord F ≃ LineCoord (F.map e)` induced by `e : Iso P₁ L₁ P₂ L₂`. -/
def LineCoord.mapIso (e : Iso P₁ L₁ P₂ L₂) (F : LineFrame P₁ L₁) :
    LineCoord F ≃ LineCoord (F.map e) where
  toFun X := ⟨e.pointEquiv X.point, e.mem_iff.mpr X.mem_line⟩
  invFun Y := ⟨e.pointEquiv.symm Y.point, e.mem_lineEquiv_iff.mp Y.mem_line⟩
  left_inv X := LineCoord.ext (e.pointEquiv.symm_apply_apply X.point)
  right_inv Y := LineCoord.ext (e.pointEquiv.apply_symm_apply Y.point)

@[simp] lemma LineCoord.mapIso_point (e : Iso P₁ L₁ P₂ L₂) (F : LineFrame P₁ L₁)
    (X : LineCoord F) : (LineCoord.mapIso e F X).point = e.pointEquiv X.point := rfl

@[simp] lemma LineCoord.mapIso_zero (e : Iso P₁ L₁ P₂ L₂) (F : LineFrame P₁ L₁) :
    LineCoord.mapIso e F 0 = 0 := rfl

@[simp] lemma LineCoord.mapIso_one (e : Iso P₁ L₁ P₂ L₂) (F : LineFrame P₁ L₁) :
    LineCoord.mapIso e F 1 = 1 := rfl

variable [AffinePlane P₁ L₁] [AffinePlane P₂ L₂]

private lemma iso_lineThrough (e : Iso P₁ L₁ P₂ L₂) {p q : P₁} (hpq : p ≠ q) :
    e.lineEquiv (lineThrough (L := L₁) hpq) =
      lineThrough (L := L₂) (e.pointEquiv.injective.ne hpq) :=
  (eq_lineThrough_iff (e.pointEquiv.injective.ne hpq)).mpr
    ⟨e.mem_iff.mpr (mem_lineThrough_left hpq), e.mem_iff.mpr (mem_lineThrough_right hpq)⟩

private lemma iso_parallelThrough (e : Iso P₁ L₁ P₂ L₂) (p : P₁) (l : L₁) :
    e.lineEquiv (parallelThrough p (directionOf P₁ l)) =
      parallelThrough (e.pointEquiv p) (directionOf P₂ (e.lineEquiv l)) :=
  eq_parallelThrough_iff.mpr ⟨e.mem_iff.mpr (mem_parallelThrough _ _),
    directionOf_eq_iff.mpr
      ((e.parallel_iff (l₁ := parallelThrough p (directionOf P₁ l)) (l₂ := l)).mpr
        (parallel_parallelThrough_self p l))⟩

private lemma iso_interPoint (e : Iso P₁ L₁ P₂ L₂) {l m : L₁} (hnot : ¬ Parallel P₁ l m) :
    e.pointEquiv (AffinePlane.interPoint hnot) =
      AffinePlane.interPoint ((e.parallel_iff (l₁ := l) (l₂ := m)).not.mpr hnot) :=
  (AffinePlane.eq_interPoint_iff _).mpr
    ⟨e.mem_iff.mpr (AffinePlane.interPoint_mem_left hnot),
     e.mem_iff.mpr (AffinePlane.interPoint_mem_right hnot)⟩

/-- Incidence isomorphisms transport `lineAddStep1`. -/
lemma iso_lineAddStep1 (e : Iso P₁ L₁ P₂ L₂) {F : LineFrame P₁ L₁} {B₁ : P₁}
    (hB₁ : B₁ ∉ F.line) (A : LineCoord F) :
    e.pointEquiv (lineAddStep1 hB₁ A) =
      lineAddStep1 (e.mem_iff.not.mpr hB₁) (LineCoord.mapIso e F A) := by
  refine (AffinePlane.eq_interPoint_iff (P := P₂) (L := L₂) _).mpr ⟨?_, ?_⟩
  · have hm : e.pointEquiv (lineAddStep1 hB₁ A) ∈
        e.lineEquiv (parallelThrough B₁ (directionOf P₁ F.line)) :=
      e.mem_iff.mpr (lineAddStep1_mem_parallel_line hB₁ A)
    rwa [iso_parallelThrough] at hm
  · have hm : e.pointEquiv (lineAddStep1 hB₁ A) ∈
        e.lineEquiv (parallelThrough A.point
          (directionOf P₁ (lineThrough (L := L₁) (ne_of_mem_of_not_mem F.origin_mem hB₁)))) :=
      e.mem_iff.mpr (lineAddStep1_mem_parallel_OB₁ hB₁ A)
    rwa [iso_parallelThrough, iso_lineThrough] at hm

/-- Incidence isomorphisms transport `lineAddAux`. -/
lemma iso_lineAddAux (e : Iso P₁ L₁ P₂ L₂) {F : LineFrame P₁ L₁} {B₁ : P₁}
    (hB₁ : B₁ ∉ F.line) (A B : LineCoord F) :
    LineCoord.mapIso e F (lineAddAux hB₁ A B) =
      lineAddAux (e.mem_iff.not.mpr hB₁)
        (LineCoord.mapIso e F A) (LineCoord.mapIso e F B) := by
  refine (eq_lineAddAux_iff (e.mem_iff.not.mpr hB₁)).mpr ?_
  have hm : e.pointEquiv (lineAddAux hB₁ A B).point ∈
      e.lineEquiv (parallelThrough (lineAddStep1 hB₁ A)
        (directionOf P₁ (lineThrough (L := L₁) (ne_of_mem_of_not_mem B.mem_line hB₁)))) :=
    e.mem_iff.mpr (lineAddAux_mem_parallel hB₁ A B)
  rwa [iso_parallelThrough, iso_lineAddStep1, iso_lineThrough] at hm

/-- Incidence isomorphisms transport `lineMulStep1`. -/
lemma iso_lineMulStep1 (e : Iso P₁ L₁ P₂ L₂) {F : LineFrame P₁ L₁} {B₁ : P₁}
    (hB₁ : B₁ ∉ F.line) (A : LineCoord F) :
    e.pointEquiv (lineMulStep1 hB₁ A) =
      lineMulStep1 (e.mem_iff.not.mpr hB₁) (LineCoord.mapIso e F A) := by
  refine (AffinePlane.eq_interPoint_iff (P := P₂) (L := L₂) _).mpr ⟨?_, ?_⟩
  · have hm : e.pointEquiv (lineMulStep1 hB₁ A) ∈
        e.lineEquiv (parallelThrough A.point
          (directionOf P₁ (lineThrough (L := L₁) (ne_of_mem_of_not_mem F.unit_mem hB₁)))) :=
      e.mem_iff.mpr (lineMulStep1_mem_parallel_IB₁ hB₁ A)
    rwa [iso_parallelThrough, iso_lineThrough] at hm
  · have hm : e.pointEquiv (lineMulStep1 hB₁ A) ∈
        e.lineEquiv (lineThrough (L := L₁) (ne_of_mem_of_not_mem F.origin_mem hB₁)) :=
      e.mem_iff.mpr (lineMulStep1_mem_OB₁ hB₁ A)
    rw [iso_lineThrough] at hm
    exact hm

/-- Incidence isomorphisms transport `lineMulAux`. -/
lemma iso_lineMulAux (e : Iso P₁ L₁ P₂ L₂) {F : LineFrame P₁ L₁} {B₁ : P₁}
    (hB₁ : B₁ ∉ F.line) (A B : LineCoord F) :
    LineCoord.mapIso e F (lineMulAux hB₁ A B) =
      lineMulAux (e.mem_iff.not.mpr hB₁)
        (LineCoord.mapIso e F A) (LineCoord.mapIso e F B) := by
  refine (eq_lineMulAux_iff (e.mem_iff.not.mpr hB₁)).mpr ?_
  have hm : e.pointEquiv (lineMulAux hB₁ A B).point ∈
      e.lineEquiv (parallelThrough (lineMulStep1 hB₁ A)
        (directionOf P₁ (lineThrough (L := L₁) (ne_of_mem_of_not_mem B.mem_line hB₁)))) :=
    e.mem_iff.mpr (lineMulAux_mem_parallel hB₁ A B)
  rwa [iso_parallelThrough, iso_lineMulStep1, iso_lineThrough] at hm

/-- In Desarguesian affine planes, `LineCoord.mapIso e F` preserves addition. -/
theorem iso_lineCoord_add [IsDesarguesian P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (F : LineFrame P₁ L₁) (A B : LineCoord F) :
    LineCoord.mapIso e F (A + B) = LineCoord.mapIso e F A + LineCoord.mapIso e F B := by
  change LineCoord.mapIso e F (lineAddAux (defaultAuxPoint_not_mem F) A B) =
    lineAddAux (defaultAuxPoint_not_mem (F.map e)) (LineCoord.mapIso e F A) (LineCoord.mapIso e F B)
  rw [iso_lineAddAux, lineAddAux_indep (e.mem_iff.not.mpr (defaultAuxPoint_not_mem F))
    (defaultAuxPoint_not_mem (F.map e))]

/-- In Desarguesian affine planes, `LineCoord.mapIso e F` preserves multiplication. -/
theorem iso_lineCoord_mul [IsDesarguesian P₂ L₂]
    (e : Iso P₁ L₁ P₂ L₂) (F : LineFrame P₁ L₁) (A B : LineCoord F) :
    LineCoord.mapIso e F (A * B) = LineCoord.mapIso e F A * LineCoord.mapIso e F B := by
  change LineCoord.mapIso e F (lineMulAux (defaultAuxPoint_not_mem F) A B) =
    lineMulAux (defaultAuxPoint_not_mem (F.map e)) (LineCoord.mapIso e F A) (LineCoord.mapIso e F B)
  rw [iso_lineMulAux, lineMulAux_indep (e.mem_iff.not.mpr (defaultAuxPoint_not_mem F))
    (defaultAuxPoint_not_mem (F.map e))]

end IsoFunctoriality

section SameLineAction

variable {P L : Type*} [Membership P L] [AffinePlane P L]

/-- Induced self-map of `LineCoord F` when a collineation `f` preserves `F.line`. -/
def selfLineCoord (f : Collineation P L) (F : LineFrame P L)
    (hfL : f.lineEquiv F.line = F.line) (X : LineCoord F) : LineCoord F where
  point := f.pointEquiv X.point
  mem_line := hfL ▸ f.mem_iff.mpr X.mem_line

omit [AffinePlane P L] in
@[simp] lemma selfLineCoord_point (f : Collineation P L) (F : LineFrame P L)
    (hfL : f.lineEquiv F.line = F.line) (X : LineCoord F) :
    (selfLineCoord f F hfL X).point = f.pointEquiv X.point := rfl

/-- Explicit translation formula on `LineCoord F`: a translation `φ` preserving `F.line` acts by
`φ(X) = φ(O) + X`. -/
theorem translation_selfLineCoord_eq_add
    {φ : Collineation P L} (hφ : IsTranslation φ) (F : LineFrame P L)
    (hφL : φ.lineEquiv F.line = F.line) (X : LineCoord F) :
    selfLineCoord φ F hφL X = selfLineCoord φ F hφL 0 + X := by
  rcases eq_or_ne φ 1 with rfl | hφ1
  · have h0 : selfLineCoord (1 : Collineation P L) F hφL 0 = 0 := by ext; rfl
    rw [h0, lineCoord_zero_add]; ext; rfl
  rcases eq_or_ne X 0 with rfl | hX0
  · simp
  let B₁ := defaultAuxPoint F
  have hB₁ : B₁ ∉ F.line := defaultAuxPoint_not_mem F
  let B₁' := φ.pointEquiv B₁
  have hB₁' : B₁' ∉ F.line := by
    intro hm
    rw [← hφL] at hm
    exact hB₁ (φ.mem_iff.mp hm)
  let P₀ := selfLineCoord φ F hφL 0
  have hP₀_ne_O : P₀.point ≠ F.origin := hφ.forall_ne_of_ne_one hφ1 F.origin
  have hB₁'B₁ : B₁' ≠ B₁ := hφ.forall_ne_of_ne_one hφ1 B₁
  have htr_par : Parallel P (lineThrough (L := L) hB₁'B₁) (lineThrough (L := L) hP₀_ne_O) := by
    have htr := hφ.parallel_trace hφ1 B₁ F.origin
    exact (lineThrough_symm (L := L) hB₁'B₁).symm ▸ (lineThrough_symm (L := L) hP₀_ne_O).symm ▸ htr
  have hl_P₀O : lineThrough (L := L) hP₀_ne_O = F.line :=
    lineThrough_eq_of_mem hP₀_ne_O P₀.mem_line F.origin_mem
  have hB₁'_mem_m : B₁' ∈ parallelThrough B₁ (directionOf P F.line) := by
    have hpar : Parallel P (lineThrough (L := L) hB₁'B₁) F.line := hl_P₀O ▸ htr_par
    have hl_eq : lineThrough (L := L) hB₁'B₁ = parallelThrough B₁ (directionOf P F.line) :=
      eq_parallelThrough_iff.mpr
        ⟨mem_lineThrough_right (L := L) hB₁'B₁, directionOf_eq_iff.mpr hpar⟩
    rw [← hl_eq]; exact mem_lineThrough_left (L := L) hB₁'B₁
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hP₀B₁' := ne_of_mem_of_not_mem P₀.mem_line hB₁'
  have hpar_OB₁ : Parallel P (lineThrough (L := L) hP₀B₁') (lineThrough (L := L) hOB₁) := by
    have hline : φ.toIso.lineEquiv (lineThrough (L := L) hOB₁) = lineThrough (L := L) hP₀B₁' :=
      iso_lineThrough φ.toIso hOB₁
    rw [← hline]; exact hφ.1 (lineThrough (L := L) hOB₁)
  have hB₁'_mem_OB₁ :
      B₁' ∈ parallelThrough P₀.point (directionOf P (lineThrough (L := L) hOB₁)) := by
    have hl_eq : lineThrough (L := L) hP₀B₁' =
        parallelThrough P₀.point (directionOf P (lineThrough (L := L) hOB₁)) :=
      eq_parallelThrough_iff.mpr
        ⟨mem_lineThrough_left (L := L) hP₀B₁', directionOf_eq_iff.mpr hpar_OB₁⟩
    rw [← hl_eq]; exact mem_lineThrough_right (L := L) hP₀B₁'
  have hstep1 : lineAddStep1 hB₁ P₀ = B₁' :=
    ((AffinePlane.eq_interPoint_iff _).mpr ⟨hB₁'_mem_m, hB₁'_mem_OB₁⟩).symm
  have hXB₁ := ne_of_mem_of_not_mem X.mem_line hB₁
  have hφXB₁' := ne_of_mem_of_not_mem (selfLineCoord φ F hφL X).mem_line hB₁'
  have hpar_XB₁ : Parallel P (lineThrough (L := L) hφXB₁') (lineThrough (L := L) hXB₁) := by
    have hline : φ.toIso.lineEquiv (lineThrough (L := L) hXB₁) = lineThrough (L := L) hφXB₁' :=
      iso_lineThrough φ.toIso hXB₁
    rw [← hline]; exact hφ.1 (lineThrough (L := L) hXB₁)
  change selfLineCoord φ F hφL X = lineAddAux hB₁ P₀ X
  refine (eq_lineAddAux_iff hB₁).mpr ?_
  rw [hstep1]
  have hl_eq : lineThrough (L := L) hφXB₁' =
      parallelThrough B₁' (directionOf P (lineThrough (L := L) hXB₁)) :=
    eq_parallelThrough_iff.mpr
      ⟨mem_lineThrough_right (L := L) hφXB₁', directionOf_eq_iff.mpr hpar_XB₁⟩
  rw [← hl_eq]; exact mem_lineThrough_left (L := L) hφXB₁'

/-- Explicit dilatation formula on `LineCoord F`: a dilatation `δ` preserving `F.line` and fixing
`F.origin` acts by `δ(X) = δ(I) * X`. -/
theorem dilatation_selfLineCoord_eq_mul
    {δ : Collineation P L} (hδ : IsDilatation δ)
    (F : LineFrame P L) (hδL : δ.lineEquiv F.line = F.line)
    (hδO : δ.pointEquiv F.origin = F.origin) (X : LineCoord F) :
    selfLineCoord δ F hδL X = selfLineCoord δ F hδL 1 * X := by
  rcases eq_or_ne X 0 with rfl | hX0
  · rw [lineCoord_mul_zero]; ext; exact hδO
  let B₁ := defaultAuxPoint F
  have hB₁ : B₁ ∉ F.line := defaultAuxPoint_not_mem F
  let B₁' := δ.pointEquiv B₁
  have hB₁' : B₁' ∉ F.line := by
    intro hm
    rw [← hδL] at hm
    exact hB₁ (δ.mem_iff.mp hm)
  let C₀ := selfLineCoord δ F hδL 1
  have hOB₁ := ne_of_mem_of_not_mem F.origin_mem hB₁
  have hOB₁' : F.origin ≠ B₁' := by
    rw [← hδO]; exact δ.pointEquiv.injective.ne hOB₁
  have hB₁'_mem_OB₁ : B₁' ∈ lineThrough (L := L) hOB₁ := by
    have hpar : Parallel P (lineThrough (L := L) hOB₁') (lineThrough (L := L) hOB₁) := by
      have hline : δ.toIso.lineEquiv (lineThrough (L := L) hOB₁) = lineThrough (L := L) hOB₁' := by
        have hm0 : δ.pointEquiv F.origin ∈ δ.lineEquiv (lineThrough (L := L) hOB₁) :=
          δ.mem_iff.mpr (mem_lineThrough_left hOB₁)
        rw [hδO] at hm0
        exact (eq_lineThrough_iff hOB₁').mpr ⟨hm0, δ.mem_iff.mpr (mem_lineThrough_right hOB₁)⟩
      rw [← hline]; exact hδ (lineThrough (L := L) hOB₁)
    have hl_eq : lineThrough (L := L) hOB₁' = lineThrough (L := L) hOB₁ :=
      hpar.eq_of_mem (mem_lineThrough_left (L := L) hOB₁') (mem_lineThrough_left (L := L) hOB₁)
    rw [← hl_eq]; exact mem_lineThrough_right (L := L) hOB₁'
  have hIB₁ := ne_of_mem_of_not_mem F.unit_mem hB₁
  have hC₀B₁' := ne_of_mem_of_not_mem C₀.mem_line hB₁'
  have hpar_IB₁ : Parallel P (lineThrough (L := L) hC₀B₁') (lineThrough (L := L) hIB₁) := by
    have hline : δ.toIso.lineEquiv (lineThrough (L := L) hIB₁) = lineThrough (L := L) hC₀B₁' :=
      iso_lineThrough δ.toIso hIB₁
    rw [← hline]; exact hδ (lineThrough (L := L) hIB₁)
  have hB₁'_mem_IB₁ :
      B₁' ∈ parallelThrough C₀.point (directionOf P (lineThrough (L := L) hIB₁)) := by
    have hl_eq : lineThrough (L := L) hC₀B₁' =
        parallelThrough C₀.point (directionOf P (lineThrough (L := L) hIB₁)) :=
      eq_parallelThrough_iff.mpr
        ⟨mem_lineThrough_left (L := L) hC₀B₁', directionOf_eq_iff.mpr hpar_IB₁⟩
    rw [← hl_eq]; exact mem_lineThrough_right (L := L) hC₀B₁'
  have hstep1 : lineMulStep1 hB₁ C₀ = B₁' :=
    ((AffinePlane.eq_interPoint_iff _).mpr ⟨hB₁'_mem_IB₁, hB₁'_mem_OB₁⟩).symm
  have hXB₁ := ne_of_mem_of_not_mem X.mem_line hB₁
  have hδXB₁' := ne_of_mem_of_not_mem (selfLineCoord δ F hδL X).mem_line hB₁'
  have hpar_XB₁ : Parallel P (lineThrough (L := L) hδXB₁') (lineThrough (L := L) hXB₁) := by
    have hline : δ.toIso.lineEquiv (lineThrough (L := L) hXB₁) = lineThrough (L := L) hδXB₁' :=
      iso_lineThrough δ.toIso hXB₁
    rw [← hline]; exact hδ (lineThrough (L := L) hXB₁)
  change selfLineCoord δ F hδL X = lineMulAux hB₁ C₀ X
  refine (eq_lineMulAux_iff hB₁).mpr ?_
  rw [hstep1]
  have hl_eq : lineThrough (L := L) hδXB₁' =
      parallelThrough B₁' (directionOf P (lineThrough (L := L) hXB₁)) :=
    eq_parallelThrough_iff.mpr
      ⟨mem_lineThrough_right (L := L) hδXB₁', directionOf_eq_iff.mpr hpar_XB₁⟩
  rw [← hl_eq]; exact mem_lineThrough_left (L := L) hδXB₁'

end SameLineAction

section ParallelProjection

variable {P L : Type*} [Membership P L] [AffinePlane P L]

/-- Parallel projection of a point `p` onto a target line `l₂` along a direction `d` not parallel
to `l₂` (Section 1.2, Definition 2). -/
noncomputable def parallelProjPoint (l₂ : L) (d : Direction P L)
    (hd₂ : d ≠ directionOf P l₂) (p : P) : P :=
  AffinePlane.interPoint (not_parallel_parallelThrough hd₂ p)

lemma parallelProjPoint_mem_parallelThrough (l₂ : L) (d : Direction P L)
    (hd₂ : d ≠ directionOf P l₂) (p : P) :
    parallelProjPoint l₂ d hd₂ p ∈ parallelThrough p d :=
  AffinePlane.interPoint_mem_left (not_parallel_parallelThrough hd₂ p)

lemma parallelProjPoint_mem_right (l₂ : L) (d : Direction P L)
    (hd₂ : d ≠ directionOf P l₂) (p : P) :
    parallelProjPoint l₂ d hd₂ p ∈ l₂ :=
  AffinePlane.interPoint_mem_right (not_parallel_parallelThrough hd₂ p)

lemma eq_parallelProjPoint_iff {l₂ : L} {d : Direction P L}
    (hd₂ : d ≠ directionOf P l₂) {p q : P} :
    q = parallelProjPoint l₂ d hd₂ p ↔ q ∈ parallelThrough p d ∧ q ∈ l₂ :=
  AffinePlane.eq_interPoint_iff (not_parallel_parallelThrough hd₂ p)

lemma parallelProjPoint_self_of_mem {l₂ : L} {d : Direction P L}
    (hd₂ : d ≠ directionOf P l₂) {p : P} (hp : p ∈ l₂) :
    parallelProjPoint l₂ d hd₂ p = p :=
  ((eq_parallelProjPoint_iff hd₂).mpr ⟨mem_parallelThrough p d, hp⟩).symm

lemma parallelProjPoint_parallelProjPoint {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {p : P} (hp : p ∈ l₁) :
    parallelProjPoint l₁ d hd₁ (parallelProjPoint l₂ d hd₂ p) = p := by
  refine ((eq_parallelProjPoint_iff hd₁).mpr ⟨?_, hp⟩).symm
  have hl : parallelThrough (parallelProjPoint l₂ d hd₂ p) d = parallelThrough p d :=
    (eq_parallelThrough_iff.mpr
      ⟨parallelProjPoint_mem_parallelThrough l₂ d hd₂ p, directionOf_parallelThrough p d⟩).symm
  rw [hl]; exact mem_parallelThrough p d

/-- Parallel projection `P_P : {p // p ∈ l₁} ≃ {q // q ∈ l₂}` between two lines `l₁, l₂` along a
direction `d` not parallel to `l₁` or `l₂` is a bijection (Section 1.2, Definition 2). -/
noncomputable def parallelProjEquiv (l₁ l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) :
    {p : P // p ∈ l₁} ≃ {q : P // q ∈ l₂} where
  toFun p := ⟨parallelProjPoint l₂ d hd₂ p.1, parallelProjPoint_mem_right l₂ d hd₂ p.1⟩
  invFun q := ⟨parallelProjPoint l₁ d hd₁ q.1, parallelProjPoint_mem_right l₁ d hd₁ q.1⟩
  left_inv p := Subtype.ext (parallelProjPoint_parallelProjPoint hd₁ hd₂ p.2)
  right_inv q := Subtype.ext (parallelProjPoint_parallelProjPoint hd₂ hd₁ q.2)

/-- Parallelism property of parallel projection: for distinct `A, B ∈ l₁` not fixed by `P_P`,
the projection rays `A P_P(A)` and `B P_P(B)` are parallel of direction `d`. -/
lemma parallelProjPoint_ray_parallel {l₂ : L} {d : Direction P L}
    (hd₂ : d ≠ directionOf P l₂) {p q : P}
    (hp : p ≠ parallelProjPoint l₂ d hd₂ p) (hq : q ≠ parallelProjPoint l₂ d hd₂ q) :
    Parallel P (lineThrough (L := L) hp) (lineThrough (L := L) hq) := by
  have hl₁ : lineThrough (L := L) hp = parallelThrough p d := by
    have hdir : directionOf P (lineThrough (L := L) hp) = d :=
      (congrArg (directionOf P) (lineThrough_eq_of_mem hp (mem_parallelThrough p d)
        (parallelProjPoint_mem_parallelThrough l₂ d hd₂ p))).trans (directionOf_parallelThrough p d)
    exact eq_parallelThrough_iff.mpr ⟨mem_lineThrough_left hp, hdir⟩
  have hl₂ : lineThrough (L := L) hq = parallelThrough q d := by
    have hdir : directionOf P (lineThrough (L := L) hq) = d :=
      (congrArg (directionOf P) (lineThrough_eq_of_mem hq (mem_parallelThrough q d)
        (parallelProjPoint_mem_parallelThrough l₂ d hd₂ q))).trans (directionOf_parallelThrough q d)
    exact eq_parallelThrough_iff.mpr ⟨mem_lineThrough_left hq, hdir⟩
  rw [hl₁, hl₂]
  exact directionOf_eq_iff.mp
    ((directionOf_parallelThrough p d).trans (directionOf_parallelThrough q d).symm)

/-- Transport of a `LineFrame F` onto `l₂` along parallel projection in direction `d`. -/
noncomputable def LineFrame.parallelProj (F : LineFrame P L) (l₂ : L)
    (d : Direction P L) (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) :
    LineFrame P L where
  line := l₂
  origin := parallelProjPoint l₂ d hd₂ F.origin
  unit := parallelProjPoint l₂ d hd₂ F.unit
  origin_mem := parallelProjPoint_mem_right l₂ d hd₂ F.origin
  unit_mem := parallelProjPoint_mem_right l₂ d hd₂ F.unit
  origin_ne_unit := fun h ↦ F.origin_ne_unit <|
    congrArg Subtype.val ((parallelProjEquiv F.line l₂ d hd₁ hd₂).injective
      (Subtype.ext h :
        parallelProjEquiv F.line l₂ d hd₁ hd₂ ⟨F.origin, F.origin_mem⟩ =
          parallelProjEquiv F.line l₂ d hd₁ hd₂ ⟨F.unit, F.unit_mem⟩))

/-- Bijection `LineCoord F ≃ LineCoord (F.parallelProj l₂ d hd₁ hd₂)` induced by parallel
projection. -/
noncomputable def LineCoord.parallelProj (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) :
    LineCoord F ≃ LineCoord (F.parallelProj l₂ d hd₁ hd₂) where
  toFun X := ⟨parallelProjPoint l₂ d hd₂ X.point, parallelProjPoint_mem_right l₂ d hd₂ X.point⟩
  invFun Y :=
    ⟨parallelProjPoint F.line d hd₁ Y.point, parallelProjPoint_mem_right F.line d hd₁ Y.point⟩
  left_inv X := LineCoord.ext (parallelProjPoint_parallelProjPoint hd₁ hd₂ X.mem_line)
  right_inv Y := LineCoord.ext (parallelProjPoint_parallelProjPoint hd₂ hd₁ Y.mem_line)

@[simp] lemma LineCoord.parallelProj_point (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) (X : LineCoord F) :
    (LineCoord.parallelProj F l₂ d hd₁ hd₂ X).point = parallelProjPoint l₂ d hd₂ X.point := rfl

@[simp] lemma LineCoord.parallelProj_zero (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ 0 = 0 := rfl

@[simp] lemma LineCoord.parallelProj_one (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ 1 = 1 := rfl

section ParallelProjMorphism

variable [IsDesarguesian P L]

omit [AffinePlane P L] [IsDesarguesian P L] in
private lemma frame_eq_point_congr {F G : LineFrame P L} (hFG : F = G) (X : LineCoord F) :
    (hFG ▸ X : LineCoord G).point = X.point := by
  subst hFG; rfl

omit [IsDesarguesian P L] in
private lemma frame_eq_add_congr {F G : LineFrame P L} (hFG : F = G) (A B : LineCoord F) :
    (hFG ▸ (A + B) : LineCoord G) = (hFG ▸ A) + (hFG ▸ B) := by
  subst hFG; rfl

omit [IsDesarguesian P L] in
private lemma frame_eq_mul_congr {F G : LineFrame P L} (hFG : F = G) (A B : LineCoord F) :
    (hFG ▸ (A * B) : LineCoord G) = (hFG ▸ A) * (hFG ▸ B) := by
  subst hFG; rfl

omit [IsDesarguesian P L] in
private lemma parallel_parallelThrough_dir (p q : P) (d : Direction P L) :
    Parallel P (parallelThrough p d) (parallelThrough q d) :=
  directionOf_eq_iff.mp
    ((directionOf_parallelThrough p d).trans (directionOf_parallelThrough q d).symm)

omit [IsDesarguesian P L] in
private lemma lineThrough_parallel_dir {p q r : P} {d : Direction P L} (hpq : p ≠ q)
    (hp : p ∈ parallelThrough r d) (hq : q ∈ parallelThrough r d) :
    Parallel P (lineThrough (L := L) hpq) (parallelThrough r d) :=
  lineThrough_parallel_parallelThrough (l := parallelThrough r d) hpq
    (by rwa [directionOf_parallelThrough]) (by rwa [directionOf_parallelThrough])

omit [IsDesarguesian P L] in
private lemma parallelProj_add_of_eq (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂)
    (heq : F.line = l₂) (A B : LineCoord F) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ (A + B) =
      LineCoord.parallelProj F l₂ d hd₁ hd₂ A + LineCoord.parallelProj F l₂ d hd₁ hd₂ B := by
  subst heq
  have hF : F.parallelProj F.line d hd₁ hd₂ = F := by
    cases F with
    | mk line origin unit origin_mem unit_mem origin_ne_unit =>
      simp only [LineFrame.parallelProj,
        parallelProjPoint_self_of_mem hd₂ origin_mem,
        parallelProjPoint_self_of_mem hd₂ unit_mem]
  have hid : ∀ X : LineCoord F,
      LineCoord.parallelProj F F.line d hd₁ hd₂ X = hF.symm ▸ X := by
    intro X
    have hp := parallelProjPoint_self_of_mem hd₂ X.mem_line
    have hc := frame_eq_point_congr hF.symm X
    exact LineCoord.ext (hp.trans hc.symm)
  rw [hid (A + B), hid A, hid B]
  exact frame_eq_add_congr hF.symm A B

omit [IsDesarguesian P L] in
private lemma parallelProj_mul_of_eq (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂)
    (heq : F.line = l₂) (A B : LineCoord F) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ (A * B) =
      LineCoord.parallelProj F l₂ d hd₁ hd₂ A * LineCoord.parallelProj F l₂ d hd₁ hd₂ B := by
  subst heq
  have hF : F.parallelProj F.line d hd₁ hd₂ = F := by
    cases F with
    | mk line origin unit origin_mem unit_mem origin_ne_unit =>
      simp only [LineFrame.parallelProj,
        parallelProjPoint_self_of_mem hd₂ origin_mem,
        parallelProjPoint_self_of_mem hd₂ unit_mem]
  have hid : ∀ X : LineCoord F,
      LineCoord.parallelProj F F.line d hd₁ hd₂ X = hF.symm ▸ X := by
    intro X
    have hp := parallelProjPoint_self_of_mem hd₂ X.mem_line
    have hc := frame_eq_point_congr hF.symm X
    exact LineCoord.ext (hp.trans hc.symm)
  rw [hid (A * B), hid A, hid B]
  exact frame_eq_mul_congr hF.symm A B

section Perspectivity

omit [IsDesarguesian P L] in
private noncomputable def perspFoot {l₁ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (S p : P) : P :=
  AffinePlane.interPoint
    (not_parallel_parallelThrough_parallelThrough
      (d₁ := d) (d₂ := directionOf P l₁) (hd := hd₁) S p)

omit [IsDesarguesian P L] in
private lemma perspFoot_mem_axis {l₁ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (S p : P) :
    perspFoot hd₁ S p ∈ parallelThrough S d :=
  AffinePlane.interPoint_mem_left _

omit [IsDesarguesian P L] in
private lemma perspFoot_mem_parallel {l₁ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (S p : P) :
    perspFoot hd₁ S p ∈ parallelThrough p (directionOf P l₁) :=
  AffinePlane.interPoint_mem_right _

omit [IsDesarguesian P L] in
private lemma perspFoot_self_of_mem_axis {l₁ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) {S p : P} (hp : p ∈ parallelThrough S d) :
    perspFoot hd₁ S p = p :=
  ((AffinePlane.eq_interPoint_iff _).mpr ⟨hp, mem_parallelThrough p _⟩).symm

omit [IsDesarguesian P L] in
private lemma perspFoot_eq_of_mem_line {l₁ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) {S p : P} (hS : S ∈ l₁) (hp : p ∈ l₁) :
    perspFoot hd₁ S p = S := by
  have hl : parallelThrough p (directionOf P l₁) = l₁ :=
    (eq_parallelThrough_iff.mpr ⟨hp, rfl⟩).symm
  refine ((AffinePlane.eq_interPoint_iff _).mpr ⟨mem_parallelThrough S d, ?_⟩).symm
  rw [hl]; exact hS

omit [IsDesarguesian P L] in
private noncomputable def perspPt {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) (S p : P) : P :=
  AffinePlane.interPoint
    (not_parallel_parallelThrough_parallelThrough
      (d₁ := directionOf P l₂) (d₂ := d) (hd := hd₂.symm)
      (perspFoot hd₁ S p) p)

omit [IsDesarguesian P L] in
private lemma perspPt_mem_parallel_l₂ {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) (S p : P) :
    perspPt hd₁ hd₂ S p ∈ parallelThrough (perspFoot hd₁ S p) (directionOf P l₂) :=
  AffinePlane.interPoint_mem_left _

omit [IsDesarguesian P L] in
private lemma perspPt_mem_ray {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) (S p : P) :
    perspPt hd₁ hd₂ S p ∈ parallelThrough p d :=
  AffinePlane.interPoint_mem_right _

omit [IsDesarguesian P L] in
private lemma perspPt_self_of_mem_axis {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {S p : P} (hp : p ∈ parallelThrough S d) :
    perspPt hd₁ hd₂ S p = p := by
  have hf := perspFoot_self_of_mem_axis hd₁ hp
  refine ((AffinePlane.eq_interPoint_iff _).mpr ⟨?_, mem_parallelThrough p d⟩).symm
  rw [hf]; exact mem_parallelThrough p _

omit [IsDesarguesian P L] in
private lemma perspPt_eq_parallelProjPoint {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    {S p : P} (hSl₁ : S ∈ l₁) (hSl₂ : S ∈ l₂) (hp : p ∈ l₁) :
    perspPt hd₁ hd₂ S p = parallelProjPoint l₂ d hd₂ p := by
  have hf := perspFoot_eq_of_mem_line hd₁ hSl₁ hp
  have hl : parallelThrough (perspFoot hd₁ S p) (directionOf P l₂) = l₂ := by
    rw [hf]; exact (eq_parallelThrough_iff.mpr ⟨hSl₂, rfl⟩).symm
  have hm : perspPt hd₁ hd₂ S p ∈ parallelThrough (perspFoot hd₁ S p) (directionOf P l₂) :=
    perspPt_mem_parallel_l₂ hd₁ hd₂ S p
  rw [hl] at hm
  exact (eq_parallelProjPoint_iff hd₂).mpr ⟨perspPt_mem_ray hd₁ hd₂ S p, hm⟩

omit [IsDesarguesian P L] in
private lemma perspPt_involutive {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) (S p : P) :
    perspPt hd₂ hd₁ S (perspPt hd₁ hd₂ S p) = p := by
  set q := perspPt hd₁ hd₂ S p
  set f := perspFoot hd₁ S p
  have hl_q : parallelThrough q (directionOf P l₂) = parallelThrough f (directionOf P l₂) :=
    (eq_parallelThrough_iff.mpr
      ⟨perspPt_mem_parallel_l₂ hd₁ hd₂ S p, directionOf_parallelThrough f _⟩).symm
  have hf' : perspFoot hd₂ S q = f := by
    refine ((AffinePlane.eq_interPoint_iff _).mpr ⟨perspFoot_mem_axis hd₁ S p, ?_⟩).symm
    rw [hl_q]; exact mem_parallelThrough f _
  have hm1 : p ∈ parallelThrough (perspFoot hd₂ S q) (directionOf P l₁) := by
    rw [hf']
    have hl_p : parallelThrough p (directionOf P l₁) = parallelThrough f (directionOf P l₁) :=
      eq_parallelThrough_iff.mpr
        ⟨perspFoot_mem_parallel hd₁ S p, directionOf_parallelThrough p (directionOf P l₁)⟩
    rw [← hl_p]; exact mem_parallelThrough p _
  have hl_ray : parallelThrough q d = parallelThrough p d :=
    (eq_parallelThrough_iff.mpr ⟨perspPt_mem_ray hd₁ hd₂ S p, directionOf_parallelThrough p d⟩).symm
  have hm2 : p ∈ parallelThrough q d := by
    rw [hl_ray]; exact mem_parallelThrough p d
  have heq : p = perspPt hd₂ hd₁ S q :=
    (AffinePlane.eq_interPoint_iff _).mpr ⟨hm1, hm2⟩
  exact heq.symm

omit [IsDesarguesian P L] in
private noncomputable def perspPointEquiv {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) (S : P) : P ≃ P where
  toFun := perspPt hd₁ hd₂ S
  invFun := perspPt hd₂ hd₁ S
  left_inv := perspPt_involutive hd₁ hd₂ S
  right_inv := perspPt_involutive hd₂ hd₁ S

private lemma perspPt_collinear_of_mem {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    (hl₁₂ : directionOf P l₁ ≠ directionOf P l₂) (S : P)
    {l : L} (hdl : directionOf P l ≠ d) {p q : P}
    (hp : p ∈ l) (hq : q ∈ l)
    (hp_not_axis : p ∉ parallelThrough S d) :
    let R := AffinePlane.interPoint
      (not_parallel_parallelThrough (l := l) (d := d) (hd := hdl.symm) S)
    have hRp : R ≠ perspPt hd₁ hd₂ S p := fun heq ↦
      hp_not_axis ((perspPointEquiv hd₁ hd₂ S).injective
        (heq.symm.trans (perspPt_self_of_mem_axis hd₁ hd₂
          (AffinePlane.interPoint_mem_left _)).symm) ▸ AffinePlane.interPoint_mem_left _)
    perspPt hd₁ hd₂ S q ∈ lineThrough (L := L) hRp := by
  intro R hRp
  have hR_axis : R ∈ parallelThrough S d := AffinePlane.interPoint_mem_left _
  have hR_l : R ∈ l := AffinePlane.interPoint_mem_right _
  rcases eq_or_ne q R with rfl | hqR
  · rw [perspPt_self_of_mem_axis hd₁ hd₂ hR_axis]
    exact mem_lineThrough_left hRp
  rcases eq_or_ne q p with rfl | hqp
  · exact mem_lineThrough_right hRp
  have hpR : p ≠ R := fun heq ↦ hp_not_axis (heq ▸ hR_axis)
  have hq_not_axis : q ∉ parallelThrough S d := fun hq_ax ↦
    hqR (PartialLinear.eq_of_ne_line
      (fun h ↦ hdl ((congrArg (directionOf P) h.symm).trans (directionOf_parallelThrough S d)))
      hq_ax hR_axis hq hR_l)
  set fp := perspFoot hd₁ S p
  set fq := perspFoot hd₁ S q
  set p' := perspPt hd₁ hd₂ S p
  set q' := perspPt hd₁ hd₂ S q
  rcases eq_or_ne fp fq with hfpq | hfpq
  · have hdl_F : directionOf P l = directionOf P l₁ := by
      have hm_fp : fp ∈ parallelThrough q (directionOf P l₁) :=
        hfpq ▸ perspFoot_mem_parallel hd₁ S q
      have hl_eq : parallelThrough fp (directionOf P l₁) = parallelThrough q (directionOf P l₁) :=
        (eq_parallelThrough_iff.mpr ⟨hm_fp, directionOf_parallelThrough q _⟩).symm
      have hl_p : parallelThrough fp (directionOf P l₁) = parallelThrough p (directionOf P l₁) :=
        (eq_parallelThrough_iff.mpr
          ⟨perspFoot_mem_parallel hd₁ S p, directionOf_parallelThrough p _⟩).symm
      have hl_pq : parallelThrough p (directionOf P l₁) = parallelThrough q (directionOf P l₁) :=
        hl_p.symm.trans hl_eq
      have hl_l : l = parallelThrough q (directionOf P l₁) :=
        eq_parallelThrough_iff.mpr ⟨hq, directionOf_eq_iff.mpr
          ((lineThrough_eq_of_mem hqp hq hp).symm ▸
            lineThrough_parallel_parallelThrough hqp (mem_parallelThrough q _)
              (hl_pq ▸ mem_parallelThrough p _))⟩
      rw [hl_l, directionOf_parallelThrough]
    have hfpR : fp = R := by
      have hl_l : l = parallelThrough p (directionOf P l₁) :=
        eq_parallelThrough_iff.mpr ⟨hp, hdl_F⟩
      exact (AffinePlane.eq_interPoint_iff _).mpr
        ⟨perspFoot_mem_axis hd₁ S p, hl_l ▸ perspFoot_mem_parallel hd₁ S p⟩
    have hpar_Rp : Parallel P (lineThrough (L := L) hRp) l₂ :=
      lineThrough_parallel_parallelThrough hRp
        (mem_parallelThrough R (directionOf P l₂))
        (hfpR ▸ perspPt_mem_parallel_l₂ hd₁ hd₂ S p)
    have hl_l' : lineThrough (L := L) hRp = parallelThrough R (directionOf P l₂) :=
      eq_parallelThrough_iff.mpr ⟨mem_lineThrough_left hRp, directionOf_eq_iff.mpr hpar_Rp⟩
    have hfqR : fq = R := hfpq.symm.trans hfpR
    have hm_q' : q' ∈ parallelThrough fq (directionOf P l₂) := perspPt_mem_parallel_l₂ hd₁ hd₂ S q
    rw [hfqR] at hm_q'
    rw [hl_l']; exact hm_q'
  · have hfp_p : fp ≠ p := fun heq ↦ hp_not_axis (heq ▸ perspFoot_mem_axis hd₁ S p)
    have hfq_q : fq ≠ q := fun heq ↦ hq_not_axis (heq ▸ perspFoot_mem_axis hd₁ S q)
    have hfp_p' : fp ≠ p' := fun heq ↦
      hp_not_axis ((perspPointEquiv hd₁ hd₂ S).injective
        (heq.symm.trans (perspPt_self_of_mem_axis hd₁ hd₂ (perspFoot_mem_axis hd₁ S p)).symm) ▸
          perspFoot_mem_axis hd₁ S p)
    have hpp' : p ≠ p' := fun heq ↦ by
      have hm_p : p ∈ parallelThrough fp (directionOf P l₂) := by
        rw [heq]; exact perspPt_mem_parallel_l₂ hd₁ hd₂ S p
      have hp_in_fp : p ∈ parallelThrough fp (directionOf P l₁) := by
        rw [← (eq_parallelThrough_iff.mpr
          ⟨perspFoot_mem_parallel hd₁ S p, directionOf_parallelThrough p (directionOf P l₁)⟩)]
        exact mem_parallelThrough p _
      have hne_l : parallelThrough fp (directionOf P l₁) ≠
          parallelThrough fp (directionOf P l₂) := fun h ↦
        hl₁₂ ((directionOf_parallelThrough fp (directionOf P l₁)).symm.trans
          ((congrArg (directionOf P) h).trans
            (directionOf_parallelThrough fp (directionOf P l₂))))
      exact hfp_p (PartialLinear.eq_of_ne_line hne_l
        (mem_parallelThrough fp (directionOf P l₁)) hp_in_fp
        (mem_parallelThrough fp (directionOf P l₂)) hm_p)
    have hax_ne_l' : parallelThrough S d ≠ lineThrough (L := L) hRp := fun heq ↦
      hp_not_axis ((perspPointEquiv hd₁ hd₂ S).injective
        ((perspPt_self_of_mem_axis hd₁ hd₂ (heq ▸ mem_lineThrough_right hRp)).symm) ▸
          (heq ▸ mem_lineThrough_right hRp))
    have hnot_Y : ¬ Parallel P (lineThrough (L := L) hRp) (parallelThrough q d) := fun hp_par ↦ by
      have hl_ax : lineThrough (L := L) hRp = parallelThrough S d :=
        (eq_parallelThrough_iff.mpr ⟨mem_lineThrough_left hRp,
          (directionOf_eq_iff.mpr hp_par).trans (directionOf_parallelThrough q d)⟩).trans
          (eq_parallelThrough_iff.mpr ⟨hR_axis, directionOf_parallelThrough S d⟩).symm
      exact hax_ne_l' hl_ax.symm
    let Y := AffinePlane.interPoint hnot_Y
    have hY_l' : Y ∈ lineThrough (L := L) hRp := AffinePlane.interPoint_mem_left hnot_Y
    have hY_qd : Y ∈ parallelThrough q d := AffinePlane.interPoint_mem_right hnot_Y
    have hqY : q ≠ Y := fun heq ↦ by
      have hq_l' : q ∈ lineThrough (L := L) hRp := by rw [heq]; exact hY_l'
      have hl := lineThrough_eq_of_mem hqR hq_l' (mem_lineThrough_left hRp)
      have hl2 := lineThrough_eq_of_mem hqR hq hR_l
      have hp'_on_l : p' ∈ l := by
        have hp'_l' : p' ∈ lineThrough (L := L) hRp := mem_lineThrough_right hRp
        rw [← hl, hl2] at hp'_l'
        exact hp'_l'
      exact hpp' (PartialLinear.eq_of_ne_line
        (fun h ↦ hdl ((congrArg (directionOf P) h).trans (directionOf_parallelThrough p d)))
        hp hp'_on_l (mem_parallelThrough p d) (perspPt_mem_ray hd₁ hd₂ S p))
    have hfqY : fq ≠ Y := fun heq ↦ by
      have hfq_qd : fq ∈ parallelThrough q d := by rw [heq]; exact hY_qd
      have hl_qd : parallelThrough q d = parallelThrough fq d :=
        eq_parallelThrough_iff.mpr ⟨hfq_qd, directionOf_parallelThrough q d⟩
      have hl_Sq : parallelThrough S d = parallelThrough fq d :=
        eq_parallelThrough_iff.mpr ⟨perspFoot_mem_axis hd₁ S q, directionOf_parallelThrough S d⟩
      have hq_ax : q ∈ parallelThrough S d := by
        rw [hl_Sq, ← hl_qd]; exact mem_parallelThrough q d
      exact hq_not_axis hq_ax
    have hp'Y : p' ≠ Y := fun heq ↦ by
      have hp'_qd : p' ∈ parallelThrough q d := by rw [heq]; exact hY_qd
      have hl_pd_qd : parallelThrough p d = parallelThrough q d :=
        (eq_parallelThrough_iff.mpr
          ⟨perspPt_mem_ray hd₁ hd₂ S p, directionOf_parallelThrough p d⟩).trans
          (eq_parallelThrough_iff.mpr ⟨hp'_qd, directionOf_parallelThrough q d⟩).symm
      have hp_qd : p ∈ parallelThrough q d := by
        rw [← hl_pd_qd]; exact mem_parallelThrough p d
      exact hqp (PartialLinear.eq_of_ne_line
        (fun h ↦ hdl ((congrArg (directionOf P) h).trans (directionOf_parallelThrough q d)))
        hq hp (mem_parallelThrough q d) hp_qd)
    have hl_ne_ax : l ≠ parallelThrough S d := fun heq ↦ hp_not_axis (heq ▸ hp)
    have hl_ne_l' : l ≠ lineThrough (L := L) hRp := fun heq ↦ by
      have hp'_l : p' ∈ l := by rw [heq]; exact mem_lineThrough_right hRp
      exact hpp' (PartialLinear.eq_of_ne_line
        (fun h ↦ hdl ((congrArg (directionOf P) h).trans (directionOf_parallelThrough p d)))
        hp hp'_l (mem_parallelThrough p d) (perspPt_mem_ray hd₁ hd₂ S p))
    have hpar_fqY : Parallel P (lineThrough (L := L) hfp_p') (lineThrough (L := L) hfqY) :=
      desargues_central_side hl_ne_ax.symm hl_ne_l' hax_ne_l'
        (perspFoot_mem_axis hd₁ S p) (perspFoot_mem_axis hd₁ S q)
        hp hq
        (mem_lineThrough_right hRp) hY_l'
        hfpq hqp.symm hp'Y
        hfp_p hpp' hfp_p'
        hfq_q hqY hfqY
        hR_axis hR_l (mem_lineThrough_left hRp)
        ((lineThrough_parallel_parallelThrough hfp_p
          (perspFoot_mem_parallel hd₁ S p) (mem_parallelThrough p _)).trans
          (lineThrough_parallel_parallelThrough hfq_q
            (perspFoot_mem_parallel hd₁ S q) (mem_parallelThrough q _)).symm)
        (((lineThrough_parallel_dir hpp'
          (mem_parallelThrough p d) (perspPt_mem_ray hd₁ hd₂ S p)).trans
          (parallel_parallelThrough_dir p q d)).trans
          (lineThrough_parallel_dir hqY
            (mem_parallelThrough q d) hY_qd).symm)
    have hY_eq : Y = q' := by
      refine (AffinePlane.eq_interPoint_iff _).mpr ⟨?_, hY_qd⟩
      have hpar_m₂ : Parallel P (lineThrough (L := L) hfqY)
          (parallelThrough fq (directionOf P l₂)) :=
        (hpar_fqY.symm.trans
          (lineThrough_parallel_dir hfp_p'
            (mem_parallelThrough fp _) (perspPt_mem_parallel_l₂ hd₁ hd₂ S p))).trans
          (parallel_parallelThrough_dir fp fq (directionOf P l₂))
      have hl := eq_parallelThrough_iff.mpr
        ⟨mem_lineThrough_left hfqY,
          (directionOf_eq_iff.mpr hpar_m₂).trans
            (directionOf_parallelThrough fq (directionOf P l₂))⟩
      change Y ∈ parallelThrough fq (directionOf P l₂)
      rw [← hl]; exact mem_lineThrough_right hfqY
    exact hY_eq ▸ hY_l'

omit [IsDesarguesian P L] in
private lemma exists_mem_line_ne_axis {d : Direction P L} (S : P) {l : L}
    (hdl : directionOf P l ≠ d) :
    ∃ p : P, p ∈ l ∧ p ∉ parallelThrough S d := by
  let R := AffinePlane.interPoint
    (not_parallel_parallelThrough (l := l) (d := d) (hd := hdl.symm) S)
  obtain ⟨x, y, hxy, hx, hy⟩ := AffinePlane.exists_pair_mem_line (P := P) l
  have hex : ∃ p : P, p ∈ l ∧ p ≠ R := by
    by_cases hxR : x = R
    · exact ⟨y, hy, fun hyR ↦ hxy (hxR.trans hyR.symm)⟩
    · exact ⟨x, hx, hxR⟩
  obtain ⟨p, hp_l, hpR⟩ := hex
  refine ⟨p, hp_l, fun hp_ax ↦ hpR ?_⟩
  exact PartialLinear.eq_of_ne_line
    (fun h ↦ hdl ((congrArg (directionOf P) h.symm).trans (directionOf_parallelThrough S d)))
    hp_ax (AffinePlane.interPoint_mem_left _) hp_l (AffinePlane.interPoint_mem_right _)

omit [IsDesarguesian P L] in
private noncomputable def perspLine {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂) (S : P) (l : L) : L := by
  classical
  by_cases hdl : directionOf P l = d
  · exact l
  · let R := AffinePlane.interPoint
      (not_parallel_parallelThrough (l := l) (d := d) (hd := Ne.symm hdl) S)
    let p := (exists_mem_line_ne_axis S hdl).choose
    have hp_not_axis : p ∉ parallelThrough S d := (exists_mem_line_ne_axis S hdl).choose_spec.2
    have hRp : R ≠ perspPt hd₁ hd₂ S p := fun heq ↦
      hp_not_axis ((perspPointEquiv hd₁ hd₂ S).injective
        (heq.symm.trans (perspPt_self_of_mem_axis hd₁ hd₂
          (AffinePlane.interPoint_mem_left _)).symm) ▸ AffinePlane.interPoint_mem_left _)
    exact lineThrough (L := L) hRp

private lemma mem_perspLine_of_mem {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    (hl₁₂ : directionOf P l₁ ≠ directionOf P l₂) (S : P)
    {l : L} {q : P} (hq : q ∈ l) :
    perspPt hd₁ hd₂ S q ∈ perspLine hd₁ hd₂ S l := by
  classical
  simp only [perspLine]
  split_ifs with hdl
  · have hl_eq : parallelThrough q d = l := (eq_parallelThrough_iff.mpr ⟨hq, hdl⟩).symm
    rw [← hl_eq]; exact perspPt_mem_ray hd₁ hd₂ S q
  · exact perspPt_collinear_of_mem hd₁ hd₂ hl₁₂ S hdl
      (exists_mem_line_ne_axis S hdl).choose_spec.1 hq
      (exists_mem_line_ne_axis S hdl).choose_spec.2

private lemma perspLine_involutive {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    (hl₁₂ : directionOf P l₁ ≠ directionOf P l₂) (S : P) (l : L) :
    perspLine hd₂ hd₁ S (perspLine hd₁ hd₂ S l) = l := by
  obtain ⟨x, y, hxy, hx, hy⟩ := AffinePlane.exists_pair_mem_line (P := P) l
  have hx' := mem_perspLine_of_mem hd₁ hd₂ hl₁₂ S hx
  have hy' := mem_perspLine_of_mem hd₁ hd₂ hl₁₂ S hy
  have hx'' := mem_perspLine_of_mem hd₂ hd₁ hl₁₂.symm S hx'
  have hy'' := mem_perspLine_of_mem hd₂ hd₁ hl₁₂.symm S hy'
  rw [perspPt_involutive] at hx'' hy''
  exact PartialLinear.eq_of_ne_point hxy hx'' hy'' hx hy

private noncomputable def perspCollineation {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    (hl₁₂ : directionOf P l₁ ≠ directionOf P l₂) (S : P) : Collineation P L where
  pointEquiv := perspPointEquiv hd₁ hd₂ S
  lineEquiv :=
    { toFun := perspLine hd₁ hd₂ S
      invFun := perspLine hd₂ hd₁ S
      left_inv := perspLine_involutive hd₁ hd₂ hl₁₂ S
      right_inv := perspLine_involutive hd₂ hd₁ hl₁₂.symm S }
  mem_iff' {p l} := by
    refine ⟨fun hp ↦ ?_, fun hp' ↦ ?_⟩
    · have h := mem_perspLine_of_mem hd₂ hd₁ hl₁₂.symm S hp
      change perspPt hd₂ hd₁ S (perspPt hd₁ hd₂ S p) ∈
        perspLine hd₂ hd₁ S (perspLine hd₁ hd₂ S l) at h
      rw [perspPt_involutive, perspLine_involutive hd₁ hd₂ hl₁₂ S] at h
      exact h
    · exact mem_perspLine_of_mem hd₁ hd₂ hl₁₂ S hp'

private lemma perspCollineation_lineEquiv_left {l₁ l₂ : L} {d : Direction P L}
    (hd₁ : d ≠ directionOf P l₁) (hd₂ : d ≠ directionOf P l₂)
    (hl₁₂ : directionOf P l₁ ≠ directionOf P l₂)
    {S : P} (hSl₁ : S ∈ l₁) (hSl₂ : S ∈ l₂) :
    (perspCollineation hd₁ hd₂ hl₁₂ S).lineEquiv l₁ = l₂ := by
  obtain ⟨x, y, hxy, hx, hy⟩ := AffinePlane.exists_pair_mem_line (P := P) l₁
  have hx' : (perspCollineation hd₁ hd₂ hl₁₂ S).pointEquiv x ∈
      (perspCollineation hd₁ hd₂ hl₁₂ S).lineEquiv l₁ :=
    (perspCollineation hd₁ hd₂ hl₁₂ S).mem_iff.mpr hx
  have hy' : (perspCollineation hd₁ hd₂ hl₁₂ S).pointEquiv y ∈
      (perspCollineation hd₁ hd₂ hl₁₂ S).lineEquiv l₁ :=
    (perspCollineation hd₁ hd₂ hl₁₂ S).mem_iff.mpr hy
  have hxe : (perspCollineation hd₁ hd₂ hl₁₂ S).pointEquiv x = parallelProjPoint l₂ d hd₂ x :=
    perspPt_eq_parallelProjPoint hd₁ hd₂ hSl₁ hSl₂ hx
  have hye : (perspCollineation hd₁ hd₂ hl₁₂ S).pointEquiv y = parallelProjPoint l₂ d hd₂ y :=
    perspPt_eq_parallelProjPoint hd₁ hd₂ hSl₁ hSl₂ hy
  exact PartialLinear.eq_of_ne_point
    ((perspCollineation hd₁ hd₂ hl₁₂ S).pointEquiv.injective.ne hxy)
    hx' hy'
    (hxe ▸ parallelProjPoint_mem_right l₂ d hd₂ x)
    (hye ▸ parallelProjPoint_mem_right l₂ d hd₂ y)

end Perspectivity

/-- Parallel projection between two non-parallel lines preserves geometric addition. -/
theorem parallelProj_add_of_not_parallel (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂)
    (hpar : ¬ Parallel P F.line l₂) (A B : LineCoord F) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ (A + B) =
      LineCoord.parallelProj F l₂ d hd₁ hd₂ A + LineCoord.parallelProj F l₂ d hd₁ hd₂ B := by
  have hl₁₂ : directionOf P F.line ≠ directionOf P l₂ := fun h ↦ hpar (directionOf_eq_iff.mp h)
  let S := AffinePlane.interPoint hpar
  have hSl₁ : S ∈ F.line := AffinePlane.interPoint_mem_left hpar
  have hSl₂ : S ∈ l₂ := AffinePlane.interPoint_mem_right hpar
  let e := (perspCollineation hd₁ hd₂ hl₁₂ S).toIso
  have hFrame : F.map e = F.parallelProj l₂ d hd₁ hd₂ := by
    have hl := perspCollineation_lineEquiv_left hd₁ hd₂ hl₁₂ hSl₁ hSl₂
    have ho := perspPt_eq_parallelProjPoint hd₁ hd₂ hSl₁ hSl₂ F.origin_mem
    have hu := perspPt_eq_parallelProjPoint hd₁ hd₂ hSl₁ hSl₂ F.unit_mem
    cases F; simp only [LineFrame.map, LineFrame.parallelProj]; congr 1
  have hCoord : ∀ X : LineCoord F,
      LineCoord.parallelProj F l₂ d hd₁ hd₂ X = hFrame ▸ LineCoord.mapIso e F X := by
    intro X
    have hp := perspPt_eq_parallelProjPoint hd₁ hd₂ hSl₁ hSl₂ X.mem_line
    have hc := frame_eq_point_congr hFrame (LineCoord.mapIso e F X)
    exact LineCoord.ext (hp.symm.trans hc.symm)
  rw [hCoord (A + B), hCoord A, hCoord B, ← frame_eq_add_congr hFrame, iso_lineCoord_add]

/-- Parallel projection between two non-parallel lines preserves geometric multiplication. -/
theorem parallelProj_mul_of_not_parallel (F : LineFrame P L) (l₂ : L) (d : Direction P L)
    (hd₁ : d ≠ directionOf P F.line) (hd₂ : d ≠ directionOf P l₂)
    (hpar : ¬ Parallel P F.line l₂) (A B : LineCoord F) :
    LineCoord.parallelProj F l₂ d hd₁ hd₂ (A * B) =
      LineCoord.parallelProj F l₂ d hd₁ hd₂ A * LineCoord.parallelProj F l₂ d hd₁ hd₂ B := by
  have hl₁₂ : directionOf P F.line ≠ directionOf P l₂ := fun h ↦ hpar (directionOf_eq_iff.mp h)
  let S := AffinePlane.interPoint hpar
  have hSl₁ : S ∈ F.line := AffinePlane.interPoint_mem_left hpar
  have hSl₂ : S ∈ l₂ := AffinePlane.interPoint_mem_right hpar
  let e := (perspCollineation hd₁ hd₂ hl₁₂ S).toIso
  have hFrame : F.map e = F.parallelProj l₂ d hd₁ hd₂ := by
    have hl := perspCollineation_lineEquiv_left hd₁ hd₂ hl₁₂ hSl₁ hSl₂
    have ho := perspPt_eq_parallelProjPoint hd₁ hd₂ hSl₁ hSl₂ F.origin_mem
    have hu := perspPt_eq_parallelProjPoint hd₁ hd₂ hSl₁ hSl₂ F.unit_mem
    cases F; simp only [LineFrame.map, LineFrame.parallelProj]; congr 1
  have hCoord : ∀ X : LineCoord F,
      LineCoord.parallelProj F l₂ d hd₁ hd₂ X = hFrame ▸ LineCoord.mapIso e F X := by
    intro X
    have hp := perspPt_eq_parallelProjPoint hd₁ hd₂ hSl₁ hSl₂ X.mem_line
    have hc := frame_eq_point_congr hFrame (LineCoord.mapIso e F X)
    exact LineCoord.ext (hp.symm.trans hc.symm)
  rw [hCoord (A * B), hCoord A, hCoord B, ← frame_eq_mul_congr hFrame, iso_lineCoord_mul]

end ParallelProjMorphism

end ParallelProjection

end Papers.arxiv_2211_16055
