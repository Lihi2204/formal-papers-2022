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

public import PaperLib.Combinatorics.Configuration.DesarguesPlane

/-!
# Desarguesian and Pappian Affine Planes and Skew-Field Coordinatization of a Line

Formalizes the incidence geometry and synthetic line arithmetic from Orgest Zaka and James F.
Peters, *Cross Ratio Geometry Advances for Four Co-Linear Points in the Desargues Affine
Plane-Skew Field* (`arXiv:2209.14241v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `AreDesarguesian`, `IsDesarguesianAffinePlane`, `IsPappianAffinePlane`: aliases for
  `Configuration.IsDesarguesConfig`, `Configuration.IsDesarguesian`, `Configuration.IsPappian`.
- `LinePoint`, `lineOI`, `originOf`, `unitOf`: line subtype and origin/unit aliases.
- `lineAddWith`, `lineMulWith`, `lineAddWith_aux_indep`, `lineMulWith_aux_indep`: synthetic
  geometric addition and multiplication and auxiliary-point independence.
- `lineAddWith_eq_configuration_lineAdd`, `lineMulWith_eq_configuration_lineMul`: compatibility
  bridges with `Configuration.AffinePlane.lineAdd` and `Configuration.AffinePlane.lineMul`.

## Source correspondence

Source `ZakaPeters-Advanced.Cross-Ratio-R3-10Sept.tex`
(`arXiv:2209.14241v1`), §§1.1–1.2 (`lines 126–220`, `fig:DesarguesAxiom`, `fig:FigureAdMult`).
-/

@[expose] public section

namespace Papers.arxiv_2209_14241

open Configuration PartialLinear AffinePlane

section IncidenceHelpers
variable {P L : Type*} [Membership P L]
lemma ne_of_mem_not_mem {p q : P} {l : L} (hp : p ∈ l) (hq : q ∉ l) : p ≠ q := fun e => hq (e ▸ hp)
lemma line_ne_of_point_not_mem {l m : L} {p : P} (hpl : p ∈ l) (hpm : p ∉ m) : l ≠ m :=
  fun e => hpm (e ▸ hpl)
lemma not_mem_of_parallel_ne {l m : L} (hpar : Parallel P l m) (hne : l ≠ m) {p : P} (hpl : p ∈ l) :
    p ∉ m := fun hpm => hne (hpar.eq_of_mem hpl hpm)
variable [AffinePlane P L]
section
variable (L)
/-- The unique line joining two distinct points `A ≠ B` in an affine plane. -/
noncomputable def joinLine {A B : P} (hAB : A ≠ B) : L := (existsUnique_line hAB).choose
@[simp] lemma left_mem_joinLine {A B : P} (hAB : A ≠ B) : A ∈ joinLine L hAB :=
  (existsUnique_line hAB).choose_spec.1.1
@[simp] lemma right_mem_joinLine {A B : P} (hAB : A ≠ B) : B ∈ joinLine L hAB :=
  (existsUnique_line hAB).choose_spec.1.2
lemma eq_joinLine_of_mem {A B : P} (hAB : A ≠ B) {l : L} (hA : A ∈ l) (hB : B ∈ l) :
    l = joinLine L hAB := (existsUnique_line hAB).choose_spec.2 l ⟨hA, hB⟩
lemma joinLine_symm {A B : P} (hAB : A ≠ B) : joinLine L hAB = joinLine L hAB.symm :=
  eq_joinLine_of_mem L hAB.symm (right_mem_joinLine L hAB) (left_mem_joinLine L hAB)
end
section
variable (P)
/-- The unique line through `p` parallel to `l` ($\ell_l^p$). -/
noncomputable def parallelLine (l : L) (p : P) : L := parallelThrough p (directionOf P l)
@[simp] lemma mem_parallelLine (l : L) (p : P) : p ∈ parallelLine P l p :=
  mem_parallelThrough p (directionOf P l)
lemma parallel_parallelLine (l : L) (p : P) : Parallel P (parallelLine P l p) l :=
  directionOf_eq_iff.mp (directionOf_parallelThrough p (directionOf P l))
lemma eq_parallelLine_of_mem_parallel {l m : L} {p : P} (hp : p ∈ m) (hpar : Parallel P m l) :
    m = parallelLine P l p := eq_parallelThrough_iff.mpr ⟨hp, directionOf_eq_iff.mpr hpar⟩
lemma parallelLine_eq_self {l : L} {p : P} (hp : p ∈ l) : parallelLine P l p = l :=
  (eq_parallelLine_of_mem_parallel P hp (Parallel.refl l)).symm
end
lemma not_parallel_of_parallel {l₁ l₂ m₁ m₂ : L} (hnp : ¬ Parallel P l₁ l₂) (h₁ : Parallel P m₁ l₁)
    (h₂ : Parallel P m₂ l₂) : ¬ Parallel P m₁ m₂ := fun h => hnp ((h₁.symm.trans h).trans h₂)
lemma not_parallel_joinLine_of_mem_not_mem {l : L} {p q : P} (hp : p ∈ l) (hq : q ∉ l)
    (hpq : p ≠ q) : ¬ Parallel P (joinLine L hpq) l :=
  fun hpar => hq ((hpar.eq_of_mem (left_mem_joinLine L hpq) hp) ▸ right_mem_joinLine L hpq)
omit [AffinePlane P L] in
/-- Transport `Parallel` along line equalities. -/
lemma pCg {l₁ l₂ m₁ m₂ : L} (hl : l₁ = l₂) (hm : m₁ = m₂) (h : Parallel P l₁ m₁) :
    Parallel P l₂ m₂ := by subst hl; subst hm; exact h
end IncidenceHelpers

section DesarguesAndPappus
/-- Two triangles `(A, B, C)` and `(A', B', C')` together with trace lines `lAA', lBB', lCC'` and
side lines `lAB, lA'B', lBC, lB'C', lAC, lA'C'` are *Desarguesian* when they satisfy the
hypotheses of Desargues' Axiom: the trace lines are either pairwise parallel or concurrent at a
point `O₀`, the five lines `lAA', lBB', lCC', lAC, lA'C'` are pairwise distinct, `lAB ≠ lA'B'` and
`lBC ≠ lB'C'`, and corresponding sides `lAB ∥ lA'B'` and `lBC ∥ lB'C'` are parallel. -/
public abbrev AreDesarguesian {P L : Type*} [Membership P L]
    (A B C A' B' C' : P) (lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L) : Prop :=
  Configuration.IsDesarguesConfig A B C A' B' C' lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C'

/-- A *Desarguesian affine plane* is a combinatorial affine plane satisfying Desargues' Axiom:
whenever triangles `(A, B, C)` and `(A', B', C')` are Desarguesian, the third sides `lAC` and
`lA'C'` are parallel. -/
public abbrev IsDesarguesianAffinePlane (P L : Type*) [Membership P L]
    [Configuration.AffinePlane P L] : Prop := Configuration.IsDesarguesian P L

/-- Pappus's hexagon condition on two distinct lines `l₁ ≠ l₂` in an affine plane: for pairwise
distinct points `A₁, B₁, C₁ ∈ l₁ \ l₂` and `A₂, B₂, C₂ ∈ l₂ \ l₁`, if `A₁B₂ ∥ A₂B₁` and
`B₁C₂ ∥ B₂C₁`, then `A₁C₂ ∥ A₂C₁`. -/
public abbrev IsPappianAffinePlane (P L : Type*) [Membership P L]
    [Configuration.AffinePlane P L] : Prop := Configuration.IsPappian P L

/-- Alias for `Configuration.IsDesarguesian.desargues`. -/
public abbrev IsDesarguesianAffinePlane.desargues := @Configuration.IsDesarguesian.desargues

/-- Alias for `Configuration.IsPappian.pappus`. -/
public abbrev IsPappianAffinePlane.pappus := @Configuration.IsPappian.pappus

section DesarguesHelpers
variable {P L : Type*} [Membership P L] [AffinePlane P L] [Configuration.IsDesarguesian P L]
private theorem desargues_of_off_traces {A B C A' B' C' : P}
    {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L} (h12 : lAA' ≠ lBB') (h13 : lAA' ≠ lCC')
    (h23 : lBB' ≠ lCC') (hOff : A ∉ lBB' ∧ A ∉ lCC' ∧ B ∉ lAA' ∧ B ∉ lCC' ∧ C ∉ lAA' ∧ C ∉ lBB' ∧
      A' ∉ lBB' ∧ A' ∉ lCC' ∧ B' ∉ lCC' ∧ C' ∉ lAA' ∧ C' ∉ lBB') (hAA' : A ≠ A') (hBB' : B ≠ B')
    (hA_1 : A ∈ lAA') (hA'_1 : A' ∈ lAA') (hB_2 : B ∈ lBB') (hB'_2 : B' ∈ lBB') (hC_3 : C ∈ lCC')
    (hC'_3 : C' ∈ lCC') (hA_AB : A ∈ lAB) (hB_AB : B ∈ lAB) (hA'_AB : A' ∈ lA'B')
    (hB'_AB : B' ∈ lA'B') (hB_BC : B ∈ lBC) (hC_BC : C ∈ lBC) (hB'_BC : B' ∈ lB'C')
    (hC'_BC : C' ∈ lB'C') (hA_AC : A ∈ lAC) (hC_AC : C ∈ lAC) (hA'_AC : A' ∈ lA'C')
    (hC'_AC : C' ∈ lA'C') (hpoc : (Parallel P lAA' lBB' ∧ Parallel P lBB' lCC') ∨
      (∃ O₀ : P, O₀ ∈ lAA' ∧ O₀ ∈ lBB' ∧ O₀ ∈ lCC'))
    (hpar_AB : Parallel P lAB lA'B') (hpar_BC : Parallel P lBC lB'C') : Parallel P lAC lA'C' := by
  obtain ⟨hA2, hA3, hB1, hB3, hC1, hC2, hA'2, hA'3, hB'3, hC'1, hC'2⟩ := hOff
  by_cases hAC_eq : lAC = lA'C'; { rw [hAC_eq] }
  refine Configuration.IsDesarguesian.desargues
    ((isDesarguesConfig_def _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨⟨hA_1, hA'_1⟩, ⟨hB_2, hB'_2⟩, ⟨hC_3, hC'_3⟩, ⟨hA_AB, hB_AB⟩, ⟨hA'_AB, hB'_AB⟩,
        ⟨hB_BC, hC_BC⟩, ⟨hB'_BC, hC'_BC⟩, ⟨hA_AC, hC_AC⟩, ⟨hA'_AC, hC'_AC⟩,
        (ne_of_mem_not_mem hC_3 hA3).symm, (ne_of_mem_not_mem hC'_3 hA'3).symm,
        fun e => hB1 ((eq_of_ne_point hAA' hA_AB (e ▸ hA'_AB) hA_1 hA'_1) ▸ hB_AB),
        fun e => hC2 ((eq_of_ne_point hBB' hB_BC (e ▸ hB'_BC) hB_2 hB'_2) ▸ hC_BC),
        by simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
             forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
           exact ⟨⟨h12, h13, fun e => hC1 (e ▸ hC_AC), fun e => hC'1 (e ▸ hC'_AC)⟩,
             ⟨h23, fun e => hC2 (e ▸ hC_AC), fun e => hC'2 (e ▸ hC'_AC)⟩,
             ⟨fun e => hA3 (e ▸ hA_AC), fun e => hA'3 (e ▸ hA'_AC)⟩, ⟨hAC_eq,
               fun _ h => nomatch h⟩⟩,
        hpar_AB, hpar_BC, hpoc⟩)
/-- Ergonomic parallel-trace form of Desargues' theorem. -/
theorem Configuration.IsDesarguesian.desargues_parallel {A B C A' B' C' : P}
    {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L} (h12 : lAA' ≠ lBB') (h13 : lAA' ≠ lCC')
    (h23 : lBB' ≠ lCC') (hp12 : Parallel P lAA' lBB') (hp23 : Parallel P lBB' lCC')
    (hAA' : A ≠ A') (hBB' : B ≠ B') (hA_1 : A ∈ lAA') (hA'_1 : A' ∈ lAA') (hB_2 : B ∈ lBB')
    (hB'_2 : B' ∈ lBB') (hC_3 : C ∈ lCC') (hC'_3 : C' ∈ lCC') (hA_AB : A ∈ lAB) (hB_AB : B ∈ lAB)
    (hA'_AB : A' ∈ lA'B') (hB'_AB : B' ∈ lA'B') (hB_BC : B ∈ lBC) (hC_BC : C ∈ lBC)
    (hB'_BC : B' ∈ lB'C') (hC'_BC : C' ∈ lB'C') (hA_AC : A ∈ lAC) (hC_AC : C ∈ lAC)
    (hA'_AC : A' ∈ lA'C') (hC'_AC : C' ∈ lA'C') (hpar_AB : Parallel P lAB lA'B')
    (hpar_BC : Parallel P lBC lB'C') : Parallel P lAC lA'C' :=
  have hp13 := hp12.trans hp23; have nm := @not_mem_of_parallel_ne P L _
  desargues_of_off_traces h12 h13 h23 ⟨nm hp12 h12 hA_1, nm hp13 h13 hA_1,
    nm hp12.symm h12.symm hB_2, nm hp23 h23 hB_2, nm hp13.symm h13.symm hC_3,
    nm hp23.symm h23.symm hC_3, nm hp12 h12 hA'_1, nm hp13 h13 hA'_1, nm hp23 h23 hB'_2,
    nm hp13.symm h13.symm hC'_3, nm hp23.symm h23.symm hC'_3⟩ hAA' hBB' hA_1 hA'_1 hB_2 hB'_2
    hC_3 hC'_3 hA_AB hB_AB hA'_AB hB'_AB hB_BC hC_BC hB'_BC hC'_BC hA_AC hC_AC hA'_AC hC'_AC
    (Or.inl ⟨hp12, hp23⟩) hpar_AB hpar_BC
/-- Ergonomic concurrent-trace form of Desargues' theorem. -/
theorem Configuration.IsDesarguesian.desargues_concurrent {O₀ A B C A' B' C' : P}
    {lAA' lBB' lCC' lAB lA'B' lBC lB'C' lAC lA'C' : L} (h12 : lAA' ≠ lBB') (h13 : lAA' ≠ lCC')
    (h23 : lBB' ≠ lCC') (hO1 : O₀ ∈ lAA') (hO2 : O₀ ∈ lBB') (hO3 : O₀ ∈ lCC') (hAO : A ≠ O₀)
    (hBO : B ≠ O₀) (hCO : C ≠ O₀) (hA'O : A' ≠ O₀) (hB'O : B' ≠ O₀) (hC'O : C' ≠ O₀)
    (hAA' : A ≠ A') (hBB' : B ≠ B') (hA_1 : A ∈ lAA') (hA'_1 : A' ∈ lAA') (hB_2 : B ∈ lBB')
    (hB'_2 : B' ∈ lBB') (hC_3 : C ∈ lCC') (hC'_3 : C' ∈ lCC') (hA_AB : A ∈ lAB) (hB_AB : B ∈ lAB)
    (hA'_AB : A' ∈ lA'B') (hB'_AB : B' ∈ lA'B') (hB_BC : B ∈ lBC) (hC_BC : C ∈ lBC)
    (hB'_BC : B' ∈ lB'C') (hC'_BC : C' ∈ lB'C') (hA_AC : A ∈ lAC) (hC_AC : C ∈ lAC)
    (hA'_AC : A' ∈ lA'C') (hC'_AC : C' ∈ lA'C') (hpar_AB : Parallel P lAB lA'B')
    (hpar_BC : Parallel P lBC lB'C') : Parallel P lAC lA'C' :=
  have nm : ∀ {x : P} {l₁ l₂ : L}, l₁ ≠ l₂ → x ≠ O₀ → x ∈ l₁ → O₀ ∈ l₁ → O₀ ∈ l₂ → x ∉ l₂ :=
    fun hne hx h1 hO1' hO2' h2 => hne (eq_of_ne_point hx h1 hO1' h2 hO2')
  desargues_of_off_traces h12 h13 h23 ⟨nm h12 hAO hA_1 hO1 hO2, nm h13 hAO hA_1 hO1 hO3,
    nm h12.symm hBO hB_2 hO2 hO1, nm h23 hBO hB_2 hO2 hO3, nm h13.symm hCO hC_3 hO3 hO1,
    nm h23.symm hCO hC_3 hO3 hO2, nm h12 hA'O hA'_1 hO1 hO2, nm h13 hA'O hA'_1 hO1 hO3,
    nm h23 hB'O hB'_2 hO2 hO3, nm h13.symm hC'O hC'_3 hO3 hO1, nm h23.symm hC'O hC'_3 hO3 hO2⟩
    hAA' hBB' hA_1 hA'_1 hB_2 hB'_2 hC_3 hC'_3 hA_AB hB_AB hA'_AB hB'_AB hB_BC hC_BC hB'_BC
    hC'_BC hA_AC hC_AC hA'_AC hC'_AC (Or.inr ⟨O₀, hO1, hO2, hO3⟩) hpar_AB hpar_BC
/-- Alias for `Configuration.IsDesarguesian.desargues_parallel`. -/
public abbrev IsDesarguesianAffinePlane.desargues_parallel :=
    @Configuration.IsDesarguesian.desargues_parallel
/-- Alias for `Configuration.IsDesarguesian.desargues_concurrent`. -/
public abbrev IsDesarguesianAffinePlane.desargues_concurrent :=
  @Configuration.IsDesarguesian.desargues_concurrent
end DesarguesHelpers
end DesarguesAndPappus

section LineArithmetic
/-- The subtype of points incident with a line `l : L`. -/
public abbrev LinePoint (P : Type*) {L : Type*} [Membership P L]
    (l : L) : Type _ := Configuration.AffinePlane.LinePoint l
/-- The unique line $\ell^{OI}$ determined by two distinct points `O ≠ I`. -/
public noncomputable abbrev lineOI (L : Type*) {P : Type*} [Membership P L]
    [Configuration.AffinePlane P L] {O I : P} (hOI : O ≠ I) : L := Configuration.lineOf L hOI
/-- The origin `O` viewed as a point of `lineOI L hOI`. -/
public noncomputable abbrev originOf {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] {O I : P} (hOI : O ≠ I) : LinePoint P (lineOI L hOI) :=
  Configuration.AffinePlane.lineZero L hOI
/-- The unit `I` viewed as a point of `lineOI L hOI`. -/
public noncomputable abbrev unitOf {P L : Type*} [Membership P L]
    [Configuration.AffinePlane P L] {O I : P} (hOI : O ≠ I) : LinePoint P (lineOI L hOI) :=
  Configuration.AffinePlane.lineOne L hOI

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

section Constructions
variable {P L : Type*} [Membership P L] [AffinePlane P L]
/-- Every line `l` admits an auxiliary point `B₁ ∉ l` (Step 1 of addition and multiplication). -/
lemma exists_not_mem_line (l : L) : ∃ B₁ : P, B₁ ∉ l := by
  obtain ⟨p₁, p₂, p₃, _, _, _, hnc⟩ := exists_noncollinear (P := P) (L := L)
  exact by_cases (fun h₁ : p₁ ∈ l => by_cases (fun h₂ : p₂ ∈ l =>
    ⟨p₃, fun h₃ => hnc ⟨l, h₁, h₂, h₃⟩⟩) (fun h₂ => ⟨p₂, h₂⟩)) (fun h₁ => ⟨p₁, h₁⟩)
/-- A chosen canonical auxiliary point `B₁ ∉ l`. -/
noncomputable def auxPoint (l : L) : {B₁ : P // B₁ ∉ l} :=
  ⟨(exists_not_mem_line l).choose, (exists_not_mem_line l).choose_spec⟩
lemma not_parallel_add_aux {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) :
    ¬ Parallel P (pL P l B₁) (pL P (jL L (ne_of_mem_not_mem O.2 hB₁)) A.1) :=
  npP (fun h => npJ O.2 hB₁ _ h.symm) (ppL P l B₁) (ppL P _ A.1)
/-- Step 2 of the Addition Algorithm: auxiliary point $P_1 = \ell_{OI}^{B_1} \cap \ell_{OB_1}^A$. -/
noncomputable def addAuxPoint {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A : LinePoint P l) : P := interPoint (not_parallel_add_aux O hB₁ A)
lemma addAuxPoint_mem_parallel {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A : LinePoint P l) : addAuxPoint O hB₁ A ∈ pL P l B₁ := interPoint_mem_left _
lemma addAuxPoint_mem_side {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) :
    addAuxPoint O hB₁ A ∈ pL P (jL L (ne_of_mem_not_mem O.2 hB₁)) A.1 := interPoint_mem_right _
lemma addAuxPoint_not_mem {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A : LinePoint P l) : addAuxPoint O hB₁ A ∉ l :=
  nmP (ppL P l B₁) (lnNe (mpL P l B₁) hB₁) (addAuxPoint_mem_parallel O hB₁ A)
lemma addAuxPoint_zero {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) :
    addAuxPoint O hB₁ O = B₁ := ((eq_interPoint_iff (not_parallel_add_aux O hB₁ O)).mpr
  ⟨mpL P l B₁, by rw [parallelLine_eq_self P (ljL L _)]; exact rjL L _⟩).symm
lemma not_parallel_add_step3 {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A B : LinePoint P l) :
    ¬ Parallel P (pL P (jL L (ne_of_mem_not_mem B.2 hB₁)) (addAuxPoint O hB₁ A)) l :=
  npP (npJ B.2 hB₁ _) (ppL P _ (addAuxPoint O hB₁ A)) (Parallel.refl l)
/-- Step 3 of the Addition Algorithm: geometric addition `lineAddWith O hB₁ A B` on `l`. -/
noncomputable def lineAddWith {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A B : LinePoint P l) : LinePoint P l :=
  ⟨interPoint (not_parallel_add_step3 O hB₁ A B), interPoint_mem_right _⟩
lemma eq_lineAddWith_iff {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A B C : LinePoint P l) : C = lineAddWith O hB₁ A B ↔
      C.1 ∈ pL P (jL L (ne_of_mem_not_mem B.2 hB₁)) (addAuxPoint O hB₁ A) :=
  ⟨fun h => h ▸ interPoint_mem_left (not_parallel_add_step3 O hB₁ A B),
   fun h => Subtype.ext ((eq_interPoint_iff (not_parallel_add_step3 O hB₁ A B)).mpr ⟨h, C.2⟩)⟩
lemma parallel_lineAddWith {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A B : LinePoint P l) : let P₁ := addAuxPoint O hB₁ A; let C := lineAddWith O hB₁ A B
    have hCP₁ : C.1 ≠ P₁ := ne_of_mem_not_mem C.2 (addAuxPoint_not_mem O hB₁ A)
    have hBB₁ : B.1 ≠ B₁ := ne_of_mem_not_mem B.2 hB₁
    Parallel P (jL L hCP₁) (jL L hBB₁) := by
  dsimp only; rw [← ejL L _ ((eq_lineAddWith_iff O hB₁ A B _).mp rfl) (mpL P (jL L _) _)]
  exact ppL P (jL L _) _
/-- Left identity `O + B = B` for geometric addition with any auxiliary point `B₁ ∉ l`. -/
theorem zero_lineAddWith {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) (B : LinePoint P l) :
    lineAddWith O hB₁ O B = B := ((eq_lineAddWith_iff O hB₁ O B B).mpr
  (by rw [addAuxPoint_zero, parallelLine_eq_self P (rjL L _)]; exact ljL L _)).symm
/-- Right identity `A + O = A` for geometric addition with any auxiliary point `B₁ ∉ l`. -/
theorem lineAddWith_zero {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) :
    lineAddWith O hB₁ A O = A := ((eq_lineAddWith_iff O hB₁ A O A).mpr
  (epL P (addAuxPoint_mem_side O hB₁ A) (ppL P _ _) ▸ mpL P _ _)).symm
lemma not_parallel_ray_side {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) :
    ¬ Parallel P (pL P (jL L (ne_of_mem_not_mem I.2 hB₁)) A.1)
      (jL L (ne_of_mem_not_mem O.2 hB₁)) := by
  refine npP (fun hpar => ?_) (ppL P _ A.1) (Parallel.refl _)
  have hIB₁ := ne_of_mem_not_mem I.2 hB₁; have hOB₁ := ne_of_mem_not_mem O.2 hB₁
  have hO_on : O.1 ∈ jL L hIB₁ := hpar.eq_of_mem (rjL L hIB₁) (rjL L hOB₁) ▸ ljL L hOB₁
  exact hB₁ (((ejL L (Subtype.coe_ne_coe.mpr hOI.symm) (ljL L hIB₁) hO_on).trans
    (ejL L (Subtype.coe_ne_coe.mpr hOI.symm) I.2 O.2).symm) ▸ rjL L hIB₁)
/-- Step 2 of the Multiplication Algorithm: auxiliary point $P_1 = \ell_{IB_1}^A \cap \ell^{OB_1}$.
-/
noncomputable def mulAuxPoint {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) : P :=
  interPoint (not_parallel_ray_side O I hOI hB₁ A)
lemma mulAuxPoint_mem_side {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) :
    mulAuxPoint O I hOI hB₁ A ∈ pL P (jL L (ne_of_mem_not_mem I.2 hB₁)) A.1 := interPoint_mem_left _
lemma mulAuxPoint_mem_ray {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) :
    mulAuxPoint O I hOI hB₁ A ∈ jL L (ne_of_mem_not_mem O.2 hB₁) := interPoint_mem_right _
lemma mulAuxPoint_eq_origin_iff {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) : mulAuxPoint O I hOI hB₁ A = O.1 ↔ A = O := by
  refine ⟨fun h => ?_, fun h => by
    subst h; exact ((eq_interPoint_iff _).mpr ⟨mpL P _ _, ljL L _⟩).symm⟩
  by_contra hAO; have hAO' : A.1 ≠ O.1 := Subtype.coe_ne_coe.mpr hAO
  have hl_eq := (ejL L hAO' (mpL P _ A.1) (h ▸ mulAuxPoint_mem_side O I hOI hB₁ A)).trans
    (ejL L hAO' A.2 O.2).symm
  exact npJ I.2 hB₁ (ne_of_mem_not_mem I.2 hB₁) ((ppL P _ A.1).symm.trans (pCg hl_eq.symm rfl
    (Parallel.refl l)))
lemma mulAuxPoint_not_mem_of_ne_origin {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) {A : LinePoint P l} (hAO : A ≠ O) :
    mulAuxPoint O I hOI hB₁ A ∉ l := fun hmem =>
  have hne := mt (mulAuxPoint_eq_origin_iff O I hOI hB₁ A).mp hAO
  hB₁ (((ejL L hne (mulAuxPoint_mem_ray O I hOI hB₁ A) (ljL L _)).trans
    (ejL L hne hmem O.2).symm) ▸ rjL L _)
lemma mulAuxPoint_one {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ l) :
    mulAuxPoint O I hOI hB₁ I = B₁ := ((eq_interPoint_iff _).mpr
  ⟨by rw [parallelLine_eq_self P (ljL L (ne_of_mem_not_mem I.2 hB₁))]; exact rjL L _, rjL L _⟩).symm
lemma not_parallel_mul_step3 {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A B : LinePoint P l) :
    ¬ Parallel P (pL P (jL L (ne_of_mem_not_mem B.2 hB₁)) (mulAuxPoint O I hOI hB₁ A)) l :=
  npP (npJ B.2 hB₁ _) (ppL P _ (mulAuxPoint O I hOI hB₁ A)) (Parallel.refl l)
/-- Step 3 of the Multiplication Algorithm: geometric multiplication
`lineMulWith O I hOI hB₁ A B`. -/
noncomputable def lineMulWith {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A B : LinePoint P l) : LinePoint P l :=
  ⟨interPoint (not_parallel_mul_step3 O I hOI hB₁ A B), interPoint_mem_right _⟩
lemma eq_lineMulWith_iff {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A B C : LinePoint P l) : C = lineMulWith O I hOI hB₁ A B ↔
      C.1 ∈ pL P (jL L (ne_of_mem_not_mem B.2 hB₁)) (mulAuxPoint O I hOI hB₁ A) :=
  ⟨fun h => h ▸ interPoint_mem_left (not_parallel_mul_step3 O I hOI hB₁ A B),
   fun h => Subtype.ext ((eq_interPoint_iff (not_parallel_mul_step3 O I hOI hB₁ A B)).mpr ⟨h, C.2⟩)⟩
/-- Left zero `O * B = O` for geometric multiplication. -/
theorem zero_lineMulWith {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (B : LinePoint P l) : lineMulWith O I hOI hB₁ O B = O :=
  ((eq_lineMulWith_iff O I hOI hB₁ O B O).mpr
    (by rw [(mulAuxPoint_eq_origin_iff O I hOI hB₁ O).mpr rfl]; exact mpL P _ O.1)).symm
/-- Right zero `A * O = O` for geometric multiplication. -/
theorem lineMulWith_zero {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) : lineMulWith O I hOI hB₁ A O = O :=
  ((eq_lineMulWith_iff O I hOI hB₁ A O O).mpr
    (by rw [parallelLine_eq_self P (mulAuxPoint_mem_ray O I hOI hB₁ A)]; exact ljL L _)).symm
/-- Left unit `I * B = B` for geometric multiplication. -/
theorem one_lineMulWith {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (B : LinePoint P l) : lineMulWith O I hOI hB₁ I B = B :=
  ((eq_lineMulWith_iff O I hOI hB₁ I B B).mpr (by
    rw [mulAuxPoint_one O I hOI hB₁, parallelLine_eq_self P (rjL L _)]; exact ljL L _)).symm
/-- Right unit `A * I = A` for geometric multiplication. -/
theorem lineMulWith_one {l : L} (O I : LinePoint P l) (hOI : O ≠ I)
    {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l) : lineMulWith O I hOI hB₁ A I = A :=
  ((eq_lineMulWith_iff O I hOI hB₁ A I A).mpr
    (epL P (mulAuxPoint_mem_side O I hOI hB₁ A) (ppL P _ _) ▸ mpL P _ A.1)).symm

private lemma mem_joinLine {p q p' q' y : P} (hpq : p ≠ q) (hpq' : p' ≠ q')
    (hp : p = p') (hq : q = q') (h : y ∈ jL L hpq) : y ∈ Configuration.lineOf L hpq' := by
  subst hp hq; rwa [← eq_lineOf (ljL L hpq) (rjL L hpq)]
private lemma mem_parallelThrough_joinLine {p q p' q' x y : P} (hpq : p ≠ q) (hpq' : p' ≠ q')
    (hp : p = p') (hq : q = q') (h : y ∈ pL P (jL L hpq) x) :
    y ∈ parallelThrough x (directionOf P (Configuration.lineOf L hpq')) := by
  subst hp hq; change y ∈ parallelThrough x (directionOf P (jL L hpq)) at h
  rwa [← eq_lineOf (ljL L hpq) (rjL L hpq)]
/-- Synthetic `lineAddWith` on `lineOI L hOI` coincides with `Configuration.AffinePlane.lineAdd`. -/
theorem lineAddWith_eq_configuration_lineAdd {O I B₁ : P} (hOI : O ≠ I)
    (hB₁ : B₁ ∉ lineOI L hOI) (A B : LinePoint P (lineOI L hOI)) :
    lineAddWith (originOf hOI) hB₁ A B = Configuration.AffinePlane.lineAdd hOI hB₁ A B :=
  (eq_lineAdd_iff hOI hB₁ A B _).mpr ⟨addAuxPoint (originOf hOI) hB₁ A,
    addAuxPoint_mem_parallel (originOf hOI) hB₁ A,
    mem_parallelThrough_joinLine _ _ (congrArg Subtype.val (lineZero_def (L := L) hOI)) rfl
      (addAuxPoint_mem_side (originOf hOI) hB₁ A),
    mem_parallelThrough_joinLine _ _ rfl rfl ((eq_lineAddWith_iff (originOf hOI) hB₁ A B _).mp rfl)⟩
/-- Synthetic `lineMulWith` on `lineOI L hOI` coincides with `Configuration.AffinePlane.lineMul`. -/
theorem lineMulWith_eq_configuration_lineMul {O I B₁ : P} (hOI : O ≠ I)
    (hB₁ : B₁ ∉ lineOI L hOI) (A B : LinePoint P (lineOI L hOI)) :
    lineMulWith (originOf hOI) (unitOf hOI) (lineZero_ne_lineOne hOI) hB₁ A B =
      Configuration.AffinePlane.lineMul hOI hB₁ A B :=
  (eq_lineMul_iff hOI hB₁ A B _).mpr ⟨mulAuxPoint (originOf hOI) (unitOf hOI) _ hB₁ A,
    mem_parallelThrough_joinLine _ _ (congrArg Subtype.val (lineOne_def (L := L) hOI)) rfl
      (mulAuxPoint_mem_side (originOf hOI) (unitOf hOI) _ hB₁ A),
    mem_joinLine _ _ (congrArg Subtype.val (lineZero_def (L := L) hOI)) rfl
      (mulAuxPoint_mem_ray (originOf hOI) (unitOf hOI) _ hB₁ A),
    mem_parallelThrough_joinLine _ _ rfl rfl
      ((eq_lineMulWith_iff (originOf hOI) (unitOf hOI) _ hB₁ A B _).mp rfl)⟩
end Constructions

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

section ShortIncidence
variable {P L : Type*} [Membership P L] [AffinePlane P L]
/-- Distinctness of an incident point and an off-line point. -/
abbrev nmem {p q : P} {l : L} (hp : p ∈ l) (hq : q ∉ l) : p ≠ q := ne_of_mem_not_mem hp hq
/-- Inequality of underlying points from inequality of `LinePoint` subtypes. -/
abbrev coe_ne {l : L} {p q : LinePoint P l} (h : p ≠ q) : p.1 ≠ q.1 :=
  Subtype.coe_ne_coe.mpr h
/-- Membership of `Y` in `joinLine L hq` when `X = Y`. -/
lemma vmJ {l : L} {X Y : LinePoint P l} {q : P} (hq : X.1 ≠ q) (h : X = Y) :
    Y.1 ∈ jL L hq := h ▸ ljL L hq
/-- Membership of `Y` in `joinLine L hq` when `X = Y`. -/
lemma vmJR {l : L} {X Y : LinePoint P l} {q : P} (hq : q ≠ X.1) (h : X = Y) :
    Y.1 ∈ jL L hq := h ▸ rjL L hq
/-- A join line crossing `l` is distinct from any line parallel to `l`. -/
lemma neJP {l : L} {p q : P} (hp : p ∈ l) (hq : q ∉ l) (hpq : p ≠ q) (r : P) :
    jL L hpq ≠ pL P l r := fun e => npJ hp hq hpq (e ▸ ppL P l r)
/-- `joinLine L hpq` is parallel to `l` when `p ∈ parallelLine P l q`. -/
lemma pJ {l : L} {p q : P} (hpq : p ≠ q) (hp : p ∈ pL P l q) :
    Parallel P (jL L hpq) l := ejL L hpq hp (mpL P l q) ▸ ppL P l q
/-- `joinLine L hpq` is parallel to `l` when `q ∈ parallelLine P l p`. -/
lemma pJs {l : L} {p q : P} (hpq : p ≠ q) (hq : q ∈ pL P l p) :
    Parallel P (jL L hpq) l := jLs L hpq ▸ pJ hpq.symm hq
/-- Membership in `parallelLine P l q` from parallelism of `joinLine L hpq` with `l`. -/
lemma mPJ {l : L} {p q : P} (hpq : p ≠ q) (hpar : Parallel P (jL L hpq) l) :
    p ∈ pL P l q := epL P (rjL L hpq) hpar ▸ ljL L hpq
/-- A point `X ≠ O` on `l` does not lie on the ray `joinLine L (O.2 ≠ B₁)`. -/
lemma nmR {l : L} {O X : LinePoint P l} {B₁ : P} (hB₁ : B₁ ∉ l) (hXO : X ≠ O) :
    X.1 ∉ jL L (nmem O.2 hB₁) :=
  fun hXr => hXO (Subtype.ext (eqPt (lnNe (rjL L (nmem O.2 hB₁)) hB₁).symm X.2 O.2 hXr (ljL L _)))
/-- No point of `l` lies on `parallelLine P l B₁` when `B₁ ∉ l`. -/
lemma nmP' {l : L} (X : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) : X.1 ∉ pL P l B₁ :=
  nmP (ppL P l B₁).symm (lnNe (mpL P l B₁) hB₁).symm X.2
/-- `parallelLine P l B₁` is distinct from `l` when `B₁ ∉ l`. -/
lemma pNe {l : L} {B₁ : P} (hB₁ : B₁ ∉ l) : pL P l B₁ ≠ l := lnNe (mpL P l B₁) hB₁
/-- `l` is distinct from the ray `joinLine L (O.2 ≠ B₁)` when `B₁ ∉ l`. -/
lemma rNe {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) :
    l ≠ jL L (nmem O.2 hB₁) := (lnNe (rjL L (nmem O.2 hB₁)) hB₁).symm
end ShortIncidence

section AuxIndependence
variable {P L : Type*} [Membership P L] [AffinePlane P L]
/-- Parallelism of the addition side `joinLine A addAuxPoint` with the ray `OB₁`. -/
lemma pAddS {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) (A : LinePoint P l)
    (hAP₁ : A.1 ≠ addP O hB₁ A) : Parallel P (jL L hAP₁) (jL L (nmem O.2 hB₁)) :=
  ejL L hAP₁ (mpL P _ A.1) (addP_ms O hB₁ A) ▸ ppL P _ A.1
/-- Parallelism of `IB₁` with the multiplication side `joinLine A mulAuxPoint`. -/
lemma pMulS {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A : LinePoint P l) (hAP₁ : A.1 ≠ mulP O I hOI hB₁ A) :
    Parallel P (jL L (nmem I.2 hB₁)) (jL L hAP₁) :=
  ejL L hAP₁ (mpL P _ A.1) (mulP_ms O I hOI hB₁ A) ▸ (ppL P _ A.1).symm
/-- Parallelism of `BB₁` with the multiplication step-3 line. -/
lemma pMulW {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ l)
    (A B : LinePoint P l) (hCP₁ : (mulW O I hOI hB₁ A B).1 ≠ mulP O I hOI hB₁ A) :
    Parallel P (jL L (nmem B.2 hB₁)) (jL L hCP₁) :=
  ejL L hCP₁ ((eqMulW O I hOI hB₁ A B _).mp rfl) (mpL P _ _) ▸ (ppL P _ _).symm
/-- `B₁ ≠ addAuxPoint O hB₁ A` when `A ≠ O`. -/
lemma aNe {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) {A : LinePoint P l}
    (hAO : A ≠ O) : B₁ ≠ addP O hB₁ A := fun e =>
  have hOB₁ := nmem O.2 hB₁
  have hB₁_mem : B₁ ∈ pL P (jL L hOB₁) A.1 :=
    Eq.subst (motive := fun x => x ∈ pL P (jL L hOB₁) A.1) e.symm (addP_ms O hB₁ A)
  have hl := (ppL P (jL L hOB₁) A.1).eq_of_mem hB₁_mem (rjL L hOB₁)
  hB₁ ((eqLn (coe_ne hAO) (hl ▸ mpL P _ A.1) (ljL L hOB₁) A.2 O.2) ▸ rjL L hOB₁)
/-- `B₁ ≠ mulAuxPoint O I hOI hB₁ A` when `A ≠ I`. -/
lemma mNe {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ l)
    {A : LinePoint P l} (hAI : A ≠ I) : B₁ ≠ mulP O I hOI hB₁ A := fun e =>
  have hIB₁ := nmem I.2 hB₁
  have hB₁_mem : B₁ ∈ pL P (jL L hIB₁) A.1 :=
    Eq.subst (motive := fun x => x ∈ pL P (jL L hIB₁) A.1) e.symm (mulP_ms O I hOI hB₁ A)
  have hl := (ppL P (jL L hIB₁) A.1).eq_of_mem hB₁_mem (rjL L hIB₁)
  hB₁ ((eqLn (coe_ne hAI) (hl ▸ mpL P _ A.1) (ljL L hIB₁) A.2 I.2) ▸ rjL L hIB₁)
/-- `B ≠ lineAddWith O hB₁ A B` when `A ≠ O`. -/
lemma aNR {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) {A : LinePoint P l}
    (hAO : A ≠ O) (B : LinePoint P l) : B ≠ addW O hB₁ A B := by
  intro hBC; let P₁ := addP O hB₁ A; let C := addW O hB₁ A B
  have hCP₁ : C.1 ≠ P₁ := nmem C.2 (addP_nm O hB₁ A); have hBB₁ := nmem B.2 hB₁
  have hl := (pAddW O hB₁ A B).eq_of_mem (vmJ hCP₁ hBC.symm) (ljL L hBB₁)
  exact aNe O hB₁ hAO (eqPt (neJP B.2 hB₁ hBB₁ B₁) (rjL L hBB₁) (hl ▸ rjL L hCP₁)
    (mpL P l B₁) (addP_mp O hB₁ A))
/-- `lineMulWith O I hOI hB₁ A B ≠ O` when `A ≠ O` and `B ≠ O`. -/
lemma mNZ {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ l)
    {A B : LinePoint P l} (hAO : A ≠ O) (hBO : B ≠ O) : mulW O I hOI hB₁ A B ≠ O := by
  intro hC; let P₁ := mulP O I hOI hB₁ A; let C := mulW O I hOI hB₁ A B
  have hOB₁ := nmem O.2 hB₁; have hBB₁ := nmem B.2 hB₁
  have hP₁O : P₁ ≠ O.1 := mt (mulP_O O I hOI hB₁ A).mp hAO
  have hCP₁ : C.1 ≠ P₁ := nmem C.2 (mulP_nm O I hOI hB₁ hAO)
  have hray := (ejL L hP₁O (rjL L hCP₁) (hC ▸ ljL L hCP₁)).trans
    (ejL L hP₁O (mulP_mr O I hOI hB₁ A) (ljL L hOB₁)).symm
  exact hBO (Subtype.ext (eqPt (rNe O hB₁) B.2 O.2
    (((hray ▸ pMulW O I hOI hB₁ A B hCP₁).eq_of_mem (rjL L hBB₁) (rjL L hOB₁)) ▸ ljL L hBB₁)
    (ljL L hOB₁)))
/-- `B ≠ lineMulWith O I hOI hB₁ A B` when `A ≠ I` and `B ≠ O`. -/
lemma mNR {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ l)
    {A B : LinePoint P l} (hAI : A ≠ I) (hBO : B ≠ O) : B ≠ mulW O I hOI hB₁ A B := by
  intro hBC; let P₁ := mulP O I hOI hB₁ A; let C := mulW O I hOI hB₁ A B
  have hOB₁ := nmem O.2 hB₁; have hBB₁ := nmem B.2 hB₁
  have hCP₁ : C.1 ≠ P₁ := nmem C.2 (mulP_nm O I hOI hB₁
    (fun hAO => hBO (hBC.trans (by rw [hAO]; exact zero_lineMulWith O I hOI hB₁ B))))
  have hl := ((pMulW O I hOI hB₁ A B hCP₁).eq_of_mem (ljL L hBB₁) (vmJ hCP₁ hBC.symm)).symm
  exact mNe O I hOI hB₁ hAI (eqPt (fun e => by
    have hB_on : B.1 ∈ jL L hOB₁ := e ▸ ljL L hBB₁
    exact hBO (Subtype.ext (eqPt (rNe O hB₁) B.2 O.2 hB_on (ljL L hOB₁))))
    (rjL L hBB₁) (hl ▸ rjL L hCP₁) (rjL L hOB₁) (mulP_mr O I hOI hB₁ A))
omit [AffinePlane P L] in
private lemma exists_ne_two {α : Type*} (a b c : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (x y : α) : ∃ z : α, (z = a ∨ z = b ∨ z = c) ∧ z ≠ x ∧ z ≠ y := by
  by_cases h1 : a ≠ x ∧ a ≠ y; { exact ⟨a, Or.inl rfl, h1⟩ }
  by_cases h2 : b ≠ x ∧ b ≠ y; { exact ⟨b, Or.inr (Or.inl rfl), h2⟩ }
  by_cases h3 : c ≠ x ∧ c ≠ y; { exact ⟨c, Or.inr (Or.inr rfl), h3⟩ }
  exfalso; rw [not_and_or, not_ne_iff, not_ne_iff] at h1 h2 h3
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3; all_goals first
    | exact hab (h1.trans h2.symm) | exact hac (h1.trans h3.symm) | exact hbc (h2.trans h3.symm)
/-- Existence of two distinct parallels to `l` when `l` has at least three points. -/
lemma exists_two_parallels_of_third_point {l : L} (O : LinePoint P l) {Q : P} (hQl : Q ∈ l)
    (hQO : Q ≠ O.1) {R : P} (hRl : R ∈ l) (hRO : R ≠ O.1) (hRQ : R ≠ Q) :
    ∃ B₁ B₁' : P, B₁ ∉ l ∧ B₁' ∉ l ∧ pL P l B₁ ≠ pL P l B₁' := by
  obtain ⟨B₁, hB₁⟩ := exists_not_mem_line (P := P) l; have hOB₁ := nmem O.2 hB₁
  let e := pointsOnEquiv (P := P) l (jL L hOB₁)
  obtain ⟨y, _, hy1, hy2⟩ := exists_ne_two (e O) (e ⟨Q, hQl⟩) (e ⟨R, hRl⟩)
    (e.injective.ne (Subtype.coe_ne_coe.mp hQO.symm))
    (e.injective.ne (Subtype.coe_ne_coe.mp hRO.symm))
    (e.injective.ne (Subtype.coe_ne_coe.mp hRQ.symm)) ⟨O.1, ljL L hOB₁⟩ ⟨B₁, rjL L hOB₁⟩
  refine ⟨B₁, y.1, hB₁, fun hYl => hB₁ ((eqLn (fun h => hy1 (Subtype.ext h))
    y.2 (ljL L hOB₁) hYl O.2) ▸ rjL L hOB₁), fun heq => hy2 (Subtype.ext (eqPt
    (fun (e' : jL L hOB₁ = pL P l y.1) => npJ O.2 hB₁ hOB₁
      (pCg (e'.trans heq.symm).symm rfl (ppL P l B₁)))
    y.2 (rjL L hOB₁) (mpL P l y.1) (heq ▸ mpL P l B₁)))⟩
/-- Existence of two distinct rays through `O` off `l`. -/
lemma exists_two_rays {l : L} (O : LinePoint P l) :
    ∃ (B₁ B₁' : P) (hB₁ : B₁ ∉ l) (hB₁' : B₁' ∉ l), jL L (nmem O.2 hB₁) ≠ jL L (nmem O.2 hB₁') := by
  obtain ⟨B₁, hB₁⟩ := exists_not_mem_line (P := P) l; have hOB₁ := nmem O.2 hB₁
  obtain ⟨d₁, d₂, d₃, hd₁₂, hd₁₃, hd₂₃⟩ := exists_three_directions (P := P) (L := L)
  obtain ⟨d, _, hdl, hdray⟩ := exists_ne_two d₁ d₂ d₃ hd₁₂ hd₁₃ hd₂₃
    (directionOf P l) (directionOf P (jL L hOB₁))
  have hnp : ¬ Parallel P (parallelThrough O.1 d) (pL P l B₁) := fun hpar => hdl
    ((directionOf_parallelThrough O.1 d).symm.trans
      (directionOf_eq_iff.mpr (hpar.trans (ppL P l B₁))))
  let B₁' := interPoint hnp
  have hB₁' : B₁' ∉ l := nmP (ppL P l B₁) (pNe hB₁) (interPoint_mem_right hnp)
  refine ⟨B₁, B₁', hB₁, hB₁', fun e => hdray (((congrArg (directionOf P) (e.trans
    (ejL L (nmem O.2 hB₁') (mem_parallelThrough O.1 d)
      (interPoint_mem_left hnp)).symm)).trans (directionOf_parallelThrough O.1 d)).symm)⟩
/-- `joinLine L hpq` is parallel to `l` when `q ∈ parallelLine P l p`. -/
lemma pJM {l : L} {p q : P} (hpq : p ≠ q) (hq : q ∈ pL P l p) :
    Parallel P (jL L hpq) l := ejL L hpq (mpL P l p) hq ▸ ppL P l p
private lemma pEqJ {l : L} {p q : P} (hpq : p ≠ q) (hq : q ∈ jL L hpq)
    (hpar : Parallel P (jL L hpq) l) : pL P l q = jL L hpq := (epL P hq hpar).symm
private lemma ePP {l : L} {p q : P} (h : p ∈ pL P l q) : pL P l p = pL P l q :=
  (epL P h (ppL P l q)).symm
private lemma injOfPar {l : L} (Q : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) {A B : LinePoint P l}
    (hpar : pL P (jL L (nmem Q.2 hB₁)) A.1 = pL P (jL L (nmem Q.2 hB₁)) B.1) : A = B :=
  have hQ := nmem Q.2 hB₁; Subtype.ext (eqPt (fun (e : pL P (jL L hQ) A.1 = l) => npJ Q.2 hB₁ hQ
    (pCg e rfl (ppL P (jL L hQ) A.1)).symm) (mpL P _ A.1) (hpar ▸ mpL P _ B.1) A.2 B.2)
/-- Injectivity of `addAuxPoint O hB₁` in `A`. -/
lemma aInj {l : L} (O : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l) {A B : LinePoint P l}
    (h : addP O hB₁ A = addP O hB₁ B) : A = B :=
  injOfPar O hB₁ ((ePP (addP_ms O hB₁ A)).symm.trans (ePP (h ▸ addP_ms O hB₁ B)))
/-- Injectivity of `mulAuxPoint O I hOI hB₁` in `A`. -/
lemma mInj {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ : P} (hB₁ : B₁ ∉ l)
    {A B : LinePoint P l} (h : mulP O I hOI hB₁ A = mulP O I hOI hB₁ B) : A = B :=
  injOfPar I hB₁ ((ePP (mulP_ms O I hOI hB₁ A)).symm.trans (ePP (h ▸ mulP_ms O I hOI hB₁ B)))
/-- `joinLine L hpq ≠ m` when `q ∉ m`. -/
lemma jNe {p q : P} (hpq : p ≠ q) {m : L} (h : q ∉ m) : jL L hpq ≠ m :=
  fun e => h (e ▸ rjL L hpq)
/-- Doubling on a two-point line yields `O`. -/
lemma aTwo {l : L} (O A : LinePoint P l) {B₁ : P} (hB₁ : B₁ ∉ l)
    (htwo : ∀ X : P, X ∈ l → X = O.1 ∨ X = A.1) : addW O hB₁ A A = O := by
  by_cases hAO : A = O; { rw [hAO, zero_lineAddWith] }
  let C := addW O hB₁ A A; by_cases hCO : C.1 = O.1; { exact Subtype.ext hCO }
  exfalso; have hOB₁ := nmem O.2 hB₁; let P₁ := addP O hB₁ A
  have hAP₁ : A.1 ≠ P₁ := nmem A.2 (addP_nm O hB₁ A)
  have hCP₁ : C.1 ≠ P₁ := nmem C.2 (addP_nm O hB₁ A); have hAB₁ := nmem A.2 hB₁
  have h1 : jL L hCP₁ = jL L hAP₁ :=
    ejL L hAP₁ ((htwo C.1 C.2).resolve_left hCO ▸ ljL L hCP₁) (rjL L hCP₁)
  have h2 : Parallel P (jL L hCP₁) (jL L hAB₁) := pAddW O hB₁ A A; rw [h1] at h2
  have hl_ab := (h2.symm.trans (pAddS O hB₁ A hAP₁)).eq_of_mem (rjL L hAB₁) (rjL L hOB₁)
  exact hB₁ ((eqLn (coe_ne hAO) (hl_ab ▸ ljL L hAB₁) (ljL L hOB₁) A.2 O.2) ▸ rjL L hOB₁)
end AuxIndependence

section
variable {P L : Type*} [Membership P L] [AffinePlane P L] [Configuration.IsDesarguesian P L]
omit [Configuration.IsDesarguesian P L] in
/-- Symmetry of parallelism under reversing both `joinLine` endpoint orders. -/
lemma pJsym {p q r s : P} (hpq : p ≠ q) (hrs : r ≠ s)
    (h : Parallel P (jL L hpq) (jL L hrs)) : Parallel P (jL L hpq.symm) (jL L hrs.symm) := by
  rwa [← jLs L hpq, ← jLs L hrs]
/-- Parallel-trace Desargues theorem formulated directly on `joinLine` segments. -/
theorem dJoin {A B C A' B' C' : P} {lAA' lBB' lCC' : L}
    {hAB : A ≠ B} {hA'B' : A' ≠ B'} {hBC : B ≠ C} {hB'C' : B' ≠ C'} {hAC : A ≠ C} {hA'C' : A' ≠ C'}
    (h12 : lAA' ≠ lBB') (h13 : lAA' ≠ lCC') (h23 : lBB' ≠ lCC') (hp₁₂ : Parallel P lAA' lBB')
    (hp₂₃ : Parallel P lBB' lCC') (hAA' : A ≠ A') (hBB' : B ≠ B') (hA_1 : A ∈ lAA')
    (hA'_1 : A' ∈ lAA') (hB_2 : B ∈ lBB') (hB'_2 : B' ∈ lBB') (hC_3 : C ∈ lCC') (hC'_3 : C' ∈ lCC')
    (hpar_AB : Parallel P (jL L hAB) (jL L hA'B')) (hpar_BC : Parallel P (jL L hBC) (jL L hB'C')) :
    Parallel P (jL L hAC) (jL L hA'C') :=
  Configuration.IsDesarguesian.desargues_parallel h12 h13 h23 hp₁₂ hp₂₃ hAA' hBB' hA_1 hA'_1 hB_2
    hB'_2 hC_3 hC'_3 (ljL L hAB) (rjL L hAB) (ljL L hA'B') (rjL L hA'B') (ljL L hBC) (rjL L hBC)
    (ljL L hB'C') (rjL L hB'C') (ljL L hAC) (rjL L hAC) (ljL L hA'C') (rjL L hA'C') hpar_AB hpar_BC
omit [AffinePlane P L] [Configuration.IsDesarguesian P L] in
/-- Distinctness of points on distinct parallel lines. -/
lemma nePar {X Y : P} {l₁ l₂ : L} (hl₁₂ : l₁ ≠ l₂) (hpar₁₂ : Parallel P l₁ l₂)
    (hX₁ : X ∈ l₁) (hY₂ : Y ∈ l₂) : X ≠ Y := fun e => hl₁₂ (hpar₁₂.eq_of_mem hX₁ (e ▸ hY₂))
/-- Parallel-trace Desargues theorem across three parallel strip lines. -/
theorem dStrips {A B C A' B' C' : P} {l₁ l₂ l₃ : L} (hl₁₂ : l₁ ≠ l₂) (hl₁₃ : l₁ ≠ l₃)
    (hl₂₃ : l₂ ≠ l₃) (hp₁₂ : Parallel P l₁ l₂) (hp₂₃ : Parallel P l₂ l₃) (hAA' : A ≠ A')
    (hBB' : B ≠ B') (hA₁ : A ∈ l₁) (hA'₁ : A' ∈ l₁) (hB₂ : B ∈ l₂) (hB'₂ : B' ∈ l₂) (hC₃ : C ∈ l₃)
    (hC'₃ : C' ∈ l₃)
    (hpar_AB : Parallel P (jL L (nePar hl₁₂ hp₁₂ hA₁ hB₂)) (jL L (nePar hl₁₂ hp₁₂ hA'₁ hB'₂)))
    (hpar_BC : Parallel P (jL L (nePar hl₂₃ hp₂₃ hB₂ hC₃)) (jL L (nePar hl₂₃ hp₂₃ hB'₂ hC'₃))) :
    Parallel P (jL L (nePar hl₁₃ (hp₁₂.trans hp₂₃) hA₁ hC₃))
      (jL L (nePar hl₁₃ (hp₁₂.trans hp₂₃) hA'₁ hC'₃)) :=
  dJoin hl₁₂ hl₁₃ hl₂₃ hp₁₂ hp₂₃ hAA' hBB' hA₁ hA'₁ hB₂ hB'₂ hC₃ hC'₃ hpar_AB hpar_BC
omit [Configuration.IsDesarguesian P L] in
/-- Distinctness of off-center points on distinct rays through `O₀`. -/
lemma neRay {O₀ X Y : P} {r₁ r₂ : L} (hr₁₂ : r₁ ≠ r₂) (hO₁ : O₀ ∈ r₁) (hO₂ : O₀ ∈ r₂)
    (hX₁ : X ∈ r₁) (hY₂ : Y ∈ r₂) (hXO : X ≠ O₀) : X ≠ Y :=
  fun e => hr₁₂ (eqLn hXO hX₁ hO₁ (e ▸ hY₂) hO₂)
/-- Concurrent-trace Desargues theorem across three rays from `O₀`. -/
theorem dRays {O₀ A B C A' B' C' : P} {r₁ r₂ r₃ : L} (hr₁₂ : r₁ ≠ r₂) (hr₁₃ : r₁ ≠ r₃)
    (hr₂₃ : r₂ ≠ r₃) (hO₁ : O₀ ∈ r₁) (hO₂ : O₀ ∈ r₂) (hO₃ : O₀ ∈ r₃) (hAO : A ≠ O₀) (hBO : B ≠ O₀)
    (hCO : C ≠ O₀) (hA'O : A' ≠ O₀) (hB'O : B' ≠ O₀) (hC'O : C' ≠ O₀) (hAA' : A ≠ A')
    (hBB' : B ≠ B') (hA₁ : A ∈ r₁) (hA'₁ : A' ∈ r₁) (hB₂ : B ∈ r₂) (hB'₂ : B' ∈ r₂)
    (hC₃ : C ∈ r₃) (hC'₃ : C' ∈ r₃) (hpar_AB : Parallel P (jL L (neRay hr₁₂ hO₁ hO₂ hA₁ hB₂ hAO))
      (jL L (neRay hr₁₂ hO₁ hO₂ hA'₁ hB'₂ hA'O)))
    (hpar_BC : Parallel P (jL L (neRay hr₂₃ hO₂ hO₃ hB₂ hC₃ hBO))
      (jL L (neRay hr₂₃ hO₂ hO₃ hB'₂ hC'₃ hB'O))) :
    Parallel P (jL L (neRay hr₁₃ hO₁ hO₃ hA₁ hC₃ hAO)) (jL L (neRay hr₁₃ hO₁ hO₃ hA'₁ hC'₃ hA'O)) :=
  Configuration.IsDesarguesian.desargues_concurrent hr₁₂ hr₁₃ hr₂₃ hO₁ hO₂ hO₃ hAO hBO hCO hA'O
    hB'O hC'O hAA' hBB' hA₁ hA'₁ hB₂ hB'₂ hC₃ hC'₃ (ljL L _) (rjL L _) (ljL L _) (rjL L _) (ljL L _)
    (rjL L _) (ljL L _) (rjL L _) (ljL L _) (rjL L (neRay hr₁₃ hO₁ hO₃ hA₁ hC₃ hAO))
    (ljL L _) (rjL L _) hpar_AB hpar_BC
/-- Parallel transport of addition auxiliary points across parallel strips. -/
lemma aTrP {l : L} (O : LinePoint P l) {B₁ B₁' : P} (hB₁ : B₁ ∉ l) (hB₁' : B₁' ∉ l)
    (hpar_ne : pL P l B₁ ≠ pL P l B₁') {A : LinePoint P l} (hAO : A ≠ O) (X : LinePoint P l) :
    let C := addW O hB₁ A X
    Parallel P (jL L (nmem X.2 hB₁')) (jL L (nmem C.2 (addP_nm O hB₁' A))) := by
  intro C; let P₁ := addP O hB₁ A; let P₁' := addP O hB₁' A
  have hOB₁ := nmem O.2 hB₁; have hAP₁ : A.1 ≠ P₁ := nmem A.2 (addP_nm O hB₁ A)
  have hAP₁' : A.1 ≠ P₁' := nmem A.2 (addP_nm O hB₁' A); have hB₁P₁ := aNe O hB₁ hAO
  exact dStrips (pNe hB₁).symm (pNe hB₁').symm hpar_ne (ppL P l B₁).symm
    ((ppL P l B₁).trans (ppL P l B₁').symm) (coe_ne (aNR O hB₁ hAO X)) hB₁P₁ X.2 C.2
    (mpL P l B₁) (addP_mp O hB₁ A) (mpL P l B₁') (addP_mp O hB₁' A) (pAddW O hB₁ A X).symm
    (dStrips (pNe hB₁) hpar_ne (pNe hB₁').symm (ppL P l B₁) (ppL P l B₁').symm
      hB₁P₁ (coe_ne hAO).symm (mpL P l B₁) (addP_mp O hB₁ A) O.2 A.2 (mpL P l B₁')
      (addP_mp O hB₁' A) (pJsym hOB₁ hAP₁ (pAddS O hB₁ A hAP₁).symm)
      (pAddS O hB₁' A hAP₁').symm)
private lemma lineAddWith_indep_par {l : L} (O : LinePoint P l) {B₁ B₁' : P} (hB₁ : B₁ ∉ l)
    (hB₁' : B₁' ∉ l) (hpn : pL P l B₁ ≠ pL P l B₁') (A B : LinePoint P l) :
    addW O hB₁ A B = addW O hB₁' A B := by
  by_cases hAO : A = O; { rw [hAO, zero_lineAddWith, zero_lineAddWith] }
  have hpar := aTrP O hB₁ hB₁' hpn hAO B; rw [eqAddW, pEqJ _ (rjL L _) hpar.symm]; exact ljL L _
omit [AffinePlane P L] [Configuration.IsDesarguesian P L] in
private lemma trans_of_two_ne {α β : Type*} (f : α → β) (g : α → α → Prop)
    (htrans : ∀ {a b c}, g a b → g b c → g a c) (hstep : ∀ {a b}, f a ≠ f b → g a b)
    (a b y z : α) (hyz : f y ≠ f z) : g a b := by
  by_cases hab : f a ≠ f b; { exact hstep hab }; push Not at hab; by_cases hay : f a ≠ f y
  · exact htrans (hstep hay) (hstep fun e => hay (hab.trans e.symm))
  · push Not at hay
    exact htrans (hstep (hay ▸ hyz)) (hstep fun e => hyz (hay.symm.trans (hab.trans e.symm)))
/-- Independence of the auxiliary point `B₁ ∉ l` for geometric addition `lineAddWith`. -/
theorem lineAddWith_aux_indep {l : L} (O : LinePoint P l) {B₁ B₁' : P} (hB₁ : B₁ ∉ l)
    (hB₁' : B₁' ∉ l) (A B : LinePoint P l) : addW O hB₁ A B = addW O hB₁' A B := by
  by_cases hpn : pL P l B₁ ≠ pL P l B₁'; { exact lineAddWith_indep_par O hB₁ hB₁' hpn A B }
  by_cases hAO : A = O; { rw [hAO, zero_lineAddWith, zero_lineAddWith] }
  by_cases hBO : B = O; { rw [hBO, lineAddWith_zero, lineAddWith_zero] }
  by_cases hex3 : ∃ Q : P, Q ∈ l ∧ Q ≠ O.1 ∧ Q ≠ A.1
  · obtain ⟨Q, hQl, hQO, hQA⟩ := hex3; obtain ⟨Y, Z, hY, hZ, hpYZ⟩ :=
      exists_two_parallels_of_third_point O A.2 (coe_ne hAO) hQl hQO hQA
    exact trans_of_two_ne (fun x : {x : P // x ∉ l} => pL P l x.1)
      (fun x y => addW O x.2 A B = addW O y.2 A B) Eq.trans
      (fun h => lineAddWith_indep_par O _ _ h A B) ⟨B₁, hB₁⟩ ⟨B₁', hB₁'⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ hpYZ
  · push Not at hex3; rw [Subtype.ext (hex3 B.1 B.2 (coe_ne hBO))]
    have ht : ∀ X : P, X ∈ l → X = O.1 ∨ X = A.1 :=
      fun X hXl => by_cases (fun h : X = O.1 => Or.inl h) (fun h => Or.inr (hex3 X hXl h))
    exact (aTwo O A hB₁ ht).trans (aTwo O A hB₁' ht).symm
/-- Parallel transport of multiplication auxiliary points across rays. -/
lemma mTrR {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ B₁' : P} (hB₁ : B₁ ∉ l)
    (hB₁' : B₁' ∉ l) (hray_ne : jL L (nmem O.2 hB₁) ≠ jL L (nmem O.2 hB₁'))
    {A : LinePoint P l} (hAO : A ≠ O) (hAI : A ≠ I) (X : LinePoint P l) :
    let C := mulW O I hOI hB₁ A X
    Parallel P (jL L (nmem X.2 hB₁')) (jL L (nmem C.2 (mulP_nm O I hOI hB₁' hAO))) := by
  intro C; have hOB₁' := nmem O.2 hB₁'; by_cases hXO : X = O
  · rcases hXO.symm with rfl
    have hC_eq : mulW O I hOI hB₁ A O = O := lineMulWith_zero O I hOI hB₁ A
    rw [(ejL L _ (Eq.subst (motive := fun x => x ∈ jL L hOB₁')
      (congrArg Subtype.val hC_eq).symm (ljL L hOB₁')) (mulP_mr O I hOI hB₁' A)).symm]
  let P₁ := mulP O I hOI hB₁ A; let P₁' := mulP O I hOI hB₁' A
  have hOB₁ := nmem O.2 hB₁; have hIB₁ := nmem I.2 hB₁
  have hP₁O : P₁ ≠ O.1 := mt (mulP_O O I hOI hB₁ A).mp hAO
  have hP₁'O : P₁' ≠ O.1 := mt (mulP_O O I hOI hB₁' A).mp hAO
  have hAP₁ : A.1 ≠ P₁ := nmem A.2 (mulP_nm O I hOI hB₁ hAO)
  have hAP₁' : A.1 ≠ P₁' := nmem A.2 (mulP_nm O I hOI hB₁' hAO); have hB₁P₁ := mNe O I hOI hB₁ hAI
  exact dRays (rNe O hB₁) (rNe O hB₁') hray_ne O.2 (ljL L hOB₁) (ljL L hOB₁') (coe_ne hXO)
    hOB₁.symm hOB₁'.symm (coe_ne (mNZ O I hOI hB₁ hAO hXO)) hP₁O hP₁'O
    (coe_ne (mNR O I hOI hB₁ hAI hXO)) hB₁P₁ X.2 C.2 (rjL L hOB₁) (mulP_mr O I hOI hB₁ A)
    (rjL L hOB₁') (mulP_mr O I hOI hB₁' A)
    (pMulW O I hOI hB₁ A X (nmem C.2 (mulP_nm O I hOI hB₁ hAO)))
    (dRays (rNe O hB₁).symm hray_ne (rNe O hB₁') (ljL L hOB₁) O.2 (ljL L hOB₁')
      hOB₁.symm (coe_ne hOI.symm) hOB₁'.symm hP₁O (coe_ne hAO) hP₁'O hB₁P₁ (coe_ne hAI).symm
      (rjL L hOB₁) (mulP_mr O I hOI hB₁ A) I.2 A.2 (rjL L hOB₁') (mulP_mr O I hOI hB₁' A)
      (pJsym hIB₁ hAP₁ (pMulS O I hOI hB₁ A hAP₁)) (pMulS O I hOI hB₁' A hAP₁'))
private lemma lineMulWith_indep_ray {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ B₁' : P}
    (hB₁ : B₁ ∉ l) (hB₁' : B₁' ∉ l) (hrn : jL L (nmem O.2 hB₁) ≠ jL L (nmem O.2 hB₁'))
    (A B : LinePoint P l) : mulW O I hOI hB₁ A B = mulW O I hOI hB₁' A B := by
  by_cases hAO : A = O; { rw [hAO, zero_lineMulWith, zero_lineMulWith] }
  by_cases hAI : A = I; { rw [hAI, one_lineMulWith, one_lineMulWith] }
  rw [eqMulW, pEqJ _ (rjL L _) (mTrR O I hOI hB₁ hB₁' hrn hAO hAI B).symm]; exact ljL L _
/-- Independence of the auxiliary point `B₁ ∉ l` for geometric multiplication `lineMulWith`. -/
theorem lineMulWith_aux_indep {l : L} (O I : LinePoint P l) (hOI : O ≠ I) {B₁ B₁' : P}
    (hB₁ : B₁ ∉ l) (hB₁' : B₁' ∉ l) (A B : LinePoint P l) :
    mulW O I hOI hB₁ A B = mulW O I hOI hB₁' A B := by
  obtain ⟨Y, Z, hY, hZ, hrYZ⟩ := exists_two_rays O
  exact trans_of_two_ne (fun x : {x : P // x ∉ l} => jL L (nmem O.2 x.2))
    (fun x y => mulW O I hOI x.2 A B = mulW O I hOI y.2 A B) Eq.trans
    (fun h => lineMulWith_indep_ray O I hOI _ _ h A B) ⟨B₁, hB₁⟩ ⟨B₁', hB₁'⟩ ⟨Y, hY⟩ ⟨Z, hZ⟩ hrYZ
end
end LineArithmetic
end Papers.arxiv_2209_14241
