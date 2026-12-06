module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02749.Semantics
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.PNat.Defs

import Mathlib.Data.List.Basic

/-!
# Colored Formulae, Proper Colorings, Saturation, and Counter-Model Extraction

Formalizes colored standpoint formulae and proper colorings $\mathrm{pcs}(\varphi)$, colored
nested sequents and their seven saturation conditions, finite counter-model extraction from
saturated colored sequents, and the explicit counter-model construction example on
$s \preceq s' \vdash \Box_{s'} p \lor \Diamond_s \neg p$, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_02749.Color`, `ColoredFormula`, `Formula.inactiveColoring`,
  `ColoredFormula.IsProperColoring`, `ColoredFormula.IsProperlyColored`,
  `Formula.properColoringList`, `Formula.pcs`: active/inactive labels, colored formulae, and
  proper colorings.
- `Papers.arxiv_2205_02749.ColoredNesting`, `ColoredSequent`, `ColoredSequent.HasActiveClash`,
  `ColoredSequent.IsSaturated`: colored nested sequents and saturation conditions.
- `Papers.arxiv_2205_02749.ColoredSequent.counterModel`,
  `ColoredSequent.counterModel_satisfiesAntecedent`,
  `ColoredSequent.not_satisfies_counterModel`: finite counter-model extraction from saturated
  colored sequents.
- `Papers.arxiv_2205_02749.Example4Standpoint`, `example4Implication`,
  `example4SaturatedSequent`, `example4_not_satisfies_counterModel`, `example4_not_valid`:
  explicit verification of the counter-model example on
  $s \preceq s' \vdash \Box_{s'} p \lor \Diamond_s \neg p$.

## Source correspondence

- `proof-search.tex` (Definition 7, lines 12--38):
  `Color`, `ColoredFormula`, `ColoredFormula.IsProperColoring`, `Formula.pcs`.
- `proof-search.tex` (Definition 8, lines 43--56):
  `ColoredSequent`, `ColoredSequent.IsSaturated`.
- `proof-search.tex` (Theorem 3, item 2, lines 243--282): `ColoredSequent.counterModel`,
  `ColoredSequent.counterModel_satisfiesAntecedent`, `ColoredSequent.not_satisfies_counterModel`.
- `proof-search.tex` (Example 4, lines 285--315):
  `example4Implication`, `example4SaturatedSequent`, `example4_not_satisfies_counterModel`,
  `example4_not_valid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02749

universe u v

/-! ### Colored Formulae and Proper Colorings -/

/-- Active ($\circ$) and inactive ($\bullet$) labels for colored standpoint formulae. -/
inductive Color : Type where
  /-- Active coloring label $\circ$. -/
  | active : Color
  /-- Inactive coloring label $\bullet$. -/
  | inactive : Color
  deriving DecidableEq

instance instFintypeColor : Fintype Color where
  elems := {.active, .inactive}
  complete c := by cases c <;> simp

/-- Colored formulae of propositional standpoint logic in negation normal form, annotating each
connective and literal occurrence with `Color`. -/
inductive ColoredFormula (P : Type u) (S : Type v) : Type (max u v) where
  /-- Colored positive atom $p^\ast$. -/
  | atom (p : P) (c : Color) : ColoredFormula P S
  /-- Colored negated atom $\neg p^\ast$. -/
  | negAtom (p : P) (c : Color) : ColoredFormula P S
  /-- Colored disjunction $(\widetilde{\varphi} \lor \widetilde{\psi})^\ast$. -/
  | or (φ ψ : ColoredFormula P S) (c : Color) : ColoredFormula P S
  /-- Colored conjunction $(\widetilde{\varphi} \land \widetilde{\psi})^\ast$. -/
  | and (φ ψ : ColoredFormula P S) (c : Color) : ColoredFormula P S
  /-- Colored necessity modality $(\Box_s \widetilde{\varphi})^\ast$. -/
  | box (s : S) (φ : ColoredFormula P S) (c : Color) : ColoredFormula P S
  /-- Colored possibility modality $(\Diamond_s \widetilde{\varphi})^\ast$. -/
  | dia (s : S) (φ : ColoredFormula P S) (c : Color) : ColoredFormula P S
  deriving DecidableEq

namespace ColoredFormula

section Basic
variable {P : Type u} {S : Type v}

/-- Outer coloring label $\ast \in \{\circ, \bullet\}$ of a colored formula. -/
def color : ColoredFormula P S → Color
  | atom _ c | negAtom _ c | or _ _ c | and _ _ c | box _ _ c | dia _ _ c => c

lemma color_def (φc : ColoredFormula P S) :
    φc.color = match φc with
      | atom _ c | negAtom _ c | or _ _ c | and _ _ c | box _ _ c | dia _ _ c => c := by
  cases φc <;> rfl

@[simp] lemma color_atom (p : P) (c : Color) :
    (atom p c : ColoredFormula P S).color = c := by rfl
@[simp] lemma color_negAtom (p : P) (c : Color) :
    (negAtom p c : ColoredFormula P S).color = c := by rfl
@[simp] lemma color_or (φc ψc : ColoredFormula P S) (c : Color) :
    (or φc ψc c).color = c := by rfl
@[simp] lemma color_and (φc ψc : ColoredFormula P S) (c : Color) :
    (and φc ψc c).color = c := by rfl
@[simp] lemma color_box (s : S) (φc : ColoredFormula P S) (c : Color) :
    (box s φc c).color = c := by rfl
@[simp] lemma color_dia (s : S) (φc : ColoredFormula P S) (c : Color) :
    (dia s φc c).color = c := by rfl

/-- Underlying uncolored formula obtained by erasing all coloring labels. -/
def erase : ColoredFormula P S → Formula P S
  | atom p _ => .atom p
  | negAtom p _ => .negAtom p
  | or φc ψc _ => .or φc.erase ψc.erase
  | and φc ψc _ => .and φc.erase ψc.erase
  | box s φc _ => .box s φc.erase
  | dia s φc _ => .dia s φc.erase

lemma erase_def (φc : ColoredFormula P S) :
    φc.erase = match φc with
      | atom p _ => .atom p
      | negAtom p _ => .negAtom p
      | or a b _ => .or a.erase b.erase
      | and a b _ => .and a.erase b.erase
      | box s a _ => .box s a.erase
      | dia s a _ => .dia s a.erase := by
  cases φc <;> rfl

@[simp] lemma erase_atom (p : P) (c : Color) :
    (atom p c : ColoredFormula P S).erase = .atom p := by rfl
@[simp] lemma erase_negAtom (p : P) (c : Color) :
    (negAtom p c : ColoredFormula P S).erase = .negAtom p := by rfl
@[simp] lemma erase_or (φc ψc : ColoredFormula P S) (c : Color) :
    (or φc ψc c).erase = .or φc.erase ψc.erase := by rfl
@[simp] lemma erase_and (φc ψc : ColoredFormula P S) (c : Color) :
    (and φc ψc c).erase = .and φc.erase ψc.erase := by rfl
@[simp] lemma erase_box (s : S) (φc : ColoredFormula P S) (c : Color) :
    (box s φc c).erase = .box s φc.erase := by rfl
@[simp] lemma erase_dia (s : S) (φc : ColoredFormula P S) (c : Color) :
    (dia s φc c).erase = .dia s φc.erase := by rfl

/-- Structural AST node count of a colored formula. -/
def astSize : ColoredFormula P S → ℕ
  | atom _ _ | negAtom _ _ => 1
  | or φc ψc _ | and φc ψc _ => 1 + φc.astSize + ψc.astSize
  | box _ φc _ | dia _ φc _ => 1 + φc.astSize

lemma astSize_def (φc : ColoredFormula P S) :
    φc.astSize = match φc with
      | atom _ _ | negAtom _ _ => 1
      | or a b _ | and a b _ => 1 + a.astSize + b.astSize
      | box _ a _ | dia _ a _ => 1 + a.astSize := by
  cases φc <;> rfl

@[simp] lemma astSize_atom (p : P) (c : Color) :
    (atom p c : ColoredFormula P S).astSize = 1 := by rfl
@[simp] lemma astSize_negAtom (p : P) (c : Color) :
    (negAtom p c : ColoredFormula P S).astSize = 1 := by rfl
@[simp] lemma astSize_or (φc ψc : ColoredFormula P S) (c : Color) :
    (or φc ψc c).astSize = 1 + φc.astSize + ψc.astSize := by rfl
@[simp] lemma astSize_and (φc ψc : ColoredFormula P S) (c : Color) :
    (and φc ψc c).astSize = 1 + φc.astSize + ψc.astSize := by rfl
@[simp] lemma astSize_box (s : S) (φc : ColoredFormula P S) (c : Color) :
    (box s φc c).astSize = 1 + φc.astSize := by rfl
@[simp] lemma astSize_dia (s : S) (φc : ColoredFormula P S) (c : Color) :
    (dia s φc c).astSize = 1 + φc.astSize := by rfl

lemma one_le_astSize (φc : ColoredFormula P S) : 1 ≤ φc.astSize := by
  cases φc <;> simp <;> omega

@[simp]
theorem astSize_erase (φc : ColoredFormula P S) : φc.erase.astSize = φc.astSize := by
  induction φc with
  | atom _ _ | negAtom _ _ => rfl
  | or _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ _ ih => simp [ih]
  | dia _ _ _ ih => simp [ih]

/-- Finite set of colored subformulae of `φc`. -/
def subformulas [DecidableEq P] [DecidableEq S] : ColoredFormula P S → Finset (ColoredFormula P S)
  | atom p c => {atom p c}
  | negAtom p c => {negAtom p c}
  | or φc ψc c => insert (or φc ψc c) (φc.subformulas ∪ ψc.subformulas)
  | and φc ψc c => insert (and φc ψc c) (φc.subformulas ∪ ψc.subformulas)
  | box s φc c => insert (box s φc c) φc.subformulas
  | dia s φc c => insert (dia s φc c) φc.subformulas

lemma subformulas_def [DecidableEq P] [DecidableEq S] (φc : ColoredFormula P S) :
    φc.subformulas = match φc with
      | atom p c => {atom p c}
      | negAtom p c => {negAtom p c}
      | or a b c => insert (or a b c) (a.subformulas ∪ b.subformulas)
      | and a b c => insert (and a b c) (a.subformulas ∪ b.subformulas)
      | box s a c => insert (box s a c) a.subformulas
      | dia s a c => insert (dia s a c) a.subformulas := by
  cases φc <;> rfl

@[simp] lemma subformulas_atom [DecidableEq P] [DecidableEq S] (p : P) (c : Color) :
    (atom p c : ColoredFormula P S).subformulas = {atom p c} := by rfl
@[simp] lemma subformulas_negAtom [DecidableEq P] [DecidableEq S] (p : P) (c : Color) :
    (negAtom p c : ColoredFormula P S).subformulas = {negAtom p c} := by rfl
@[simp] lemma subformulas_or [DecidableEq P] [DecidableEq S]
    (φc ψc : ColoredFormula P S) (c : Color) :
    (or φc ψc c).subformulas = insert (or φc ψc c) (φc.subformulas ∪ ψc.subformulas) := by rfl
@[simp] lemma subformulas_and [DecidableEq P] [DecidableEq S]
    (φc ψc : ColoredFormula P S) (c : Color) :
    (and φc ψc c).subformulas = insert (and φc ψc c) (φc.subformulas ∪ ψc.subformulas) := by rfl
@[simp] lemma subformulas_box [DecidableEq P] [DecidableEq S]
    (s : S) (φc : ColoredFormula P S) (c : Color) :
    (box s φc c).subformulas = insert (box s φc c) φc.subformulas := by rfl
@[simp] lemma subformulas_dia [DecidableEq P] [DecidableEq S]
    (s : S) (φc : ColoredFormula P S) (c : Color) :
    (dia s φc c).subformulas = insert (dia s φc c) φc.subformulas := by rfl

@[simp]
lemma self_mem_subformulas [DecidableEq P] [DecidableEq S] (φc : ColoredFormula P S) :
    φc ∈ φc.subformulas := by
  cases φc <;> simp

lemma subformulas_subset_of_mem [DecidableEq P] [DecidableEq S] {ψc φc : ColoredFormula P S}
    (h : ψc ∈ φc.subformulas) : ψc.subformulas ⊆ φc.subformulas := by
  induction φc with
  | atom p c =>
    simp only [subformulas_atom, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | negAtom p c =>
    simp only [subformulas_negAtom, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | or a b c iha ihb =>
    simp only [subformulas_or, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (iha h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | and a b c iha ihb =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (iha h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box s a c ih =>
    simp only [subformulas_box, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)
  | dia s a c ih =>
    simp only [subformulas_dia, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.rfl
    · exact (ih h).trans (Finset.subset_insert _ _)

theorem card_subformulas_le_astSize [DecidableEq P] [DecidableEq S] (φc : ColoredFormula P S) :
    φc.subformulas.card ≤ φc.astSize := by
  induction φc with
  | atom _ _ | negAtom _ _ => simp
  | or a b c iha ihb =>
    have h₁ := Finset.card_insert_le (or a b c) (a.subformulas ∪ b.subformulas)
    have h₂ := Finset.card_union_le a.subformulas b.subformulas
    simp only [subformulas_or, astSize_or]; omega
  | and a b c iha ihb =>
    have h₁ := Finset.card_insert_le (and a b c) (a.subformulas ∪ b.subformulas)
    have h₂ := Finset.card_union_le a.subformulas b.subformulas
    simp only [subformulas_and, astSize_and]; omega
  | box s a c ih =>
    have h₁ := Finset.card_insert_le (box s a c) a.subformulas
    simp only [subformulas_box, astSize_box]; omega
  | dia s a c ih =>
    have h₁ := Finset.card_insert_le (dia s a c) a.subformulas
    simp only [subformulas_dia, astSize_dia]; omega

end Basic

end ColoredFormula

namespace Formula

section InactiveColoring
variable {P : Type u} {S : Type v}

/-- Deterministic inactive coloring $f_\bullet(\varphi)$ labeling every subformula of `φ` with
`Color.inactive`. -/
def inactiveColoring : Formula P S → ColoredFormula P S
  | atom p => .atom p .inactive
  | negAtom p => .negAtom p .inactive
  | or φ ψ => .or φ.inactiveColoring ψ.inactiveColoring .inactive
  | and φ ψ => .and φ.inactiveColoring ψ.inactiveColoring .inactive
  | box s φ => .box s φ.inactiveColoring .inactive
  | dia s φ => .dia s φ.inactiveColoring .inactive

lemma inactiveColoring_def (φ : Formula P S) :
    φ.inactiveColoring = match φ with
      | atom p => .atom p .inactive
      | negAtom p => .negAtom p .inactive
      | or a b => .or a.inactiveColoring b.inactiveColoring .inactive
      | and a b => .and a.inactiveColoring b.inactiveColoring .inactive
      | box s a => .box s a.inactiveColoring .inactive
      | dia s a => .dia s a.inactiveColoring .inactive := by
  cases φ <;> rfl

@[simp] lemma inactiveColoring_atom (p : P) :
    (atom p : Formula P S).inactiveColoring = .atom p .inactive := by rfl
@[simp] lemma inactiveColoring_negAtom (p : P) :
    (negAtom p : Formula P S).inactiveColoring = .negAtom p .inactive := by rfl
@[simp] lemma inactiveColoring_or (φ ψ : Formula P S) :
    (or φ ψ).inactiveColoring = .or φ.inactiveColoring ψ.inactiveColoring .inactive := by rfl
@[simp] lemma inactiveColoring_and (φ ψ : Formula P S) :
    (and φ ψ).inactiveColoring = .and φ.inactiveColoring ψ.inactiveColoring .inactive := by rfl
@[simp] lemma inactiveColoring_box (s : S) (φ : Formula P S) :
    (box s φ).inactiveColoring = .box s φ.inactiveColoring .inactive := by rfl
@[simp] lemma inactiveColoring_dia (s : S) (φ : Formula P S) :
    (dia s φ).inactiveColoring = .dia s φ.inactiveColoring .inactive := by rfl

@[simp]
theorem erase_inactiveColoring (φ : Formula P S) : φ.inactiveColoring.erase = φ := by
  induction φ with
  | atom _ | negAtom _ => rfl
  | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ ih => simp [ih]
  | dia _ _ ih => simp [ih]

@[simp]
theorem color_inactiveColoring (φ : Formula P S) : φ.inactiveColoring.color = .inactive := by
  cases φ <;> rfl

end InactiveColoring

end Formula

namespace ColoredFormula

section ProperColoring
variable {P : Type u} {S : Type v}

/-- Non-deterministic coloring relation $\widetilde{\varphi} \in f_c(\varphi)$ for
$c \in \{\circ, \bullet\}$. -/
inductive IsProperColoring : Color → Formula P S → ColoredFormula P S → Prop where
  | atom (c : Color) (p : P) : IsProperColoring c (.atom p) (.atom p c)
  | negAtom (c : Color) (p : P) : IsProperColoring c (.negAtom p) (.negAtom p c)
  | or (c : Color) {φ ψ : Formula P S} {φc ψc : ColoredFormula P S} :
      IsProperColoring c φ φc → IsProperColoring c ψ ψc →
      IsProperColoring c (.or φ ψ) (.or φc ψc c)
  | andActiveLeft {φ ψ : Formula P S} {φc ψc : ColoredFormula P S} :
      IsProperColoring .active φ φc → IsProperColoring .inactive ψ ψc →
      IsProperColoring .active (.and φ ψ) (.and φc ψc .active)
  | andActiveRight {φ ψ : Formula P S} {φc ψc : ColoredFormula P S} :
      IsProperColoring .inactive φ φc → IsProperColoring .active ψ ψc →
      IsProperColoring .active (.and φ ψ) (.and φc ψc .active)
  | andInactive {φ ψ : Formula P S} {φc ψc : ColoredFormula P S} :
      IsProperColoring .inactive φ φc → IsProperColoring .inactive ψ ψc →
      IsProperColoring .inactive (.and φ ψ) (.and φc ψc .inactive)
  | box (c : Color) (s : S) {φ : Formula P S} {φc : ColoredFormula P S} :
      IsProperColoring c φ φc → IsProperColoring c (.box s φ) (.box s φc c)
  | dia (c : Color) (s : S) {φ : Formula P S} {φc : ColoredFormula P S} :
      IsProperColoring c φ φc → IsProperColoring c (.dia s φ) (.dia s φc c)

theorem IsProperColoring.erase_eq {c : Color} {φ : Formula P S} {φc : ColoredFormula P S}
    (h : IsProperColoring c φ φc) : φc.erase = φ := by
  induction h with
  | atom _ _ | negAtom _ _ => rfl
  | or _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | andActiveLeft _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | andActiveRight _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | andInactive _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ _ _ ih => simp [ih]
  | dia _ _ _ ih => simp [ih]

theorem IsProperColoring.color_eq {c : Color} {φ : Formula P S} {φc : ColoredFormula P S}
    (h : IsProperColoring c φ φc) : φc.color = c := by
  cases h <;> rfl

@[simp]
theorem isProperColoring_inactive_iff (φ : Formula P S) (φc : ColoredFormula P S) :
    IsProperColoring .inactive φ φc ↔ φc = φ.inactiveColoring := by
  constructor
  · intro h
    generalize hc : Color.inactive = c at h
    induction h with
    | atom _ p => subst hc; rfl
    | negAtom _ p => subst hc; rfl
    | or _ _ _ ih₁ ih₂ => subst hc; simp [ih₁ rfl, ih₂ rfl]
    | andActiveLeft _ _ _ _ => cases hc
    | andActiveRight _ _ _ _ => cases hc
    | andInactive _ _ ih₁ ih₂ => simp [ih₁ rfl, ih₂ rfl]
    | box _ _ _ ih => subst hc; simp [ih rfl]
    | dia _ _ _ ih => subst hc; simp [ih rfl]
  · rintro rfl
    induction φ with
    | atom p => exact .atom .inactive p
    | negAtom p => exact .negAtom .inactive p
    | or a b iha ihb => exact .or .inactive iha ihb
    | and a b iha ihb => exact .andInactive iha ihb
    | box s a ih => exact .box .inactive s ih
    | dia s a ih => exact .dia .inactive s ih

/-- A colored formula `φc` is properly colored when it is an active coloring of its erasure
($\widetilde{\varphi} \in f_\circ(\varphi)$). -/
def IsProperlyColored (φc : ColoredFormula P S) : Prop :=
  IsProperColoring .active φc.erase φc

lemma isProperlyColored_def (φc : ColoredFormula P S) :
    φc.IsProperlyColored = IsProperColoring .active φc.erase φc := by rfl

@[simp]
lemma isProperlyColored_iff (φc : ColoredFormula P S) :
    φc.IsProperlyColored ↔ IsProperColoring .active φc.erase φc := by rfl

theorem IsProperlyColored.color_eq_active {φc : ColoredFormula P S} (h : φc.IsProperlyColored) :
    φc.color = .active :=
  h.color_eq

end ProperColoring

end ColoredFormula

namespace Formula

section ProperColorings
variable {P : Type u} {S : Type v}

/-- Computable list enumerating all proper active colorings of `φ`. -/
def properColoringList : Formula P S → List (ColoredFormula P S)
  | atom p => [.atom p .active]
  | negAtom p => [.negAtom p .active]
  | or φ ψ =>
    φ.properColoringList.flatMap fun φc ↦
      ψ.properColoringList.map fun ψc ↦ .or φc ψc .active
  | and φ ψ =>
    (φ.properColoringList.map fun φc ↦ .and φc ψ.inactiveColoring .active) ++
      (ψ.properColoringList.map fun ψc ↦ .and φ.inactiveColoring ψc .active)
  | box s φ => φ.properColoringList.map fun φc ↦ .box s φc .active
  | dia s φ => φ.properColoringList.map fun φc ↦ .dia s φc .active

lemma properColoringList_def (φ : Formula P S) :
    φ.properColoringList = match φ with
      | atom p => [.atom p .active]
      | negAtom p => [.negAtom p .active]
      | or a b =>
        a.properColoringList.flatMap fun φc ↦
          b.properColoringList.map fun ψc ↦ .or φc ψc .active
      | and a b =>
        (a.properColoringList.map fun φc ↦ .and φc b.inactiveColoring .active) ++
          (b.properColoringList.map fun ψc ↦ .and a.inactiveColoring ψc .active)
      | box s a => a.properColoringList.map fun φc ↦ .box s φc .active
      | dia s a => a.properColoringList.map fun φc ↦ .dia s φc .active := by
  cases φ <;> rfl

@[simp]
theorem mem_properColoringList_iff (φ : Formula P S) (φc : ColoredFormula P S) :
    φc ∈ φ.properColoringList ↔ ColoredFormula.IsProperColoring .active φ φc := by
  induction φ generalizing φc with
  | atom p =>
    rw [properColoringList_def]
    simp only [List.mem_singleton]
    exact ⟨fun h ↦ h ▸ .atom .active p, fun h ↦ by cases h; rfl⟩
  | negAtom p =>
    rw [properColoringList_def]
    simp only [List.mem_singleton]
    exact ⟨fun h ↦ h ▸ .negAtom .active p, fun h ↦ by cases h; rfl⟩
  | or a b iha ihb =>
    rw [properColoringList_def]
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨ac, ha, bc, hb, rfl⟩
      exact .or .active ((iha ac).mp ha) ((ihb bc).mp hb)
    · intro h
      cases h with
      | or _ ha hb => exact ⟨_, (iha _).mpr ha, _, (ihb _).mpr hb, rfl⟩
  | and a b iha ihb =>
    rw [properColoringList_def]
    simp only [List.mem_append, List.mem_map]
    constructor
    · rintro (⟨ac, ha, rfl⟩ | ⟨bc, hb, rfl⟩)
      · exact .andActiveLeft ((iha ac).mp ha)
          ((ColoredFormula.isProperColoring_inactive_iff b _).mpr rfl)
      · exact .andActiveRight ((ColoredFormula.isProperColoring_inactive_iff a _).mpr rfl)
          ((ihb bc).mp hb)
    · intro h
      cases h with
      | andActiveLeft ha hb =>
        rw [ColoredFormula.isProperColoring_inactive_iff] at hb
        subst hb
        exact Or.inl ⟨_, (iha _).mpr ha, rfl⟩
      | andActiveRight ha hb =>
        rw [ColoredFormula.isProperColoring_inactive_iff] at ha
        subst ha
        exact Or.inr ⟨_, (ihb _).mpr hb, rfl⟩
  | box s a ih =>
    rw [properColoringList_def]
    simp only [List.mem_map]
    exact ⟨fun ⟨ac, ha, h⟩ ↦ h ▸ .box .active s ((ih ac).mp ha),
      fun h ↦ by cases h with | box _ _ ha => exact ⟨_, (ih _).mpr ha, rfl⟩⟩
  | dia s a ih =>
    rw [properColoringList_def]
    simp only [List.mem_map]
    exact ⟨fun ⟨ac, ha, h⟩ ↦ h ▸ .dia .active s ((ih ac).mp ha),
      fun h ↦ by cases h with | dia _ _ ha => exact ⟨_, (ih _).mpr ha, rfl⟩⟩

theorem properColoringList_ne_nil (φ : Formula P S) : φ.properColoringList ≠ [] := by
  induction φ with
  | atom _ | negAtom _ => rw [properColoringList_def]; simp
  | or a b iha ihb =>
    rcases List.exists_mem_of_ne_nil a.properColoringList iha with ⟨ac, ha⟩
    rcases List.exists_mem_of_ne_nil b.properColoringList ihb with ⟨bc, hb⟩
    intro hnil
    have hmem : ColoredFormula.or ac bc .active ∈ (or a b).properColoringList := by
      rw [properColoringList_def, List.mem_flatMap]
      exact ⟨ac, ha, List.mem_map.mpr ⟨bc, hb, rfl⟩⟩
    rw [hnil] at hmem; cases hmem
  | and a b iha _ =>
    rcases List.exists_mem_of_ne_nil a.properColoringList iha with ⟨ac, ha⟩
    intro hnil
    have hmem :
        ColoredFormula.and ac b.inactiveColoring .active ∈ (and a b).properColoringList := by
      rw [properColoringList_def, List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨ac, ha, rfl⟩)
    rw [hnil] at hmem; cases hmem
  | box s a ih =>
    rcases List.exists_mem_of_ne_nil a.properColoringList ih with ⟨ac, ha⟩
    intro hnil
    have hmem : ColoredFormula.box s ac .active ∈ (box s a).properColoringList := by
      rw [properColoringList_def, List.mem_map]; exact ⟨ac, ha, rfl⟩
    rw [hnil] at hmem; cases hmem
  | dia s a ih =>
    rcases List.exists_mem_of_ne_nil a.properColoringList ih with ⟨ac, ha⟩
    intro hnil
    have hmem : ColoredFormula.dia s ac .active ∈ (dia s a).properColoringList := by
      rw [properColoringList_def, List.mem_map]; exact ⟨ac, ha, rfl⟩
    rw [hnil] at hmem; cases hmem

/-- Finite set $\mathrm{pcs}(\varphi)$ of all proper colorings of `φ`. -/
def pcs [DecidableEq P] [DecidableEq S] (φ : Formula P S) : Finset (ColoredFormula P S) :=
  φ.properColoringList.toFinset

lemma pcs_def [DecidableEq P] [DecidableEq S] (φ : Formula P S) :
    φ.pcs = φ.properColoringList.toFinset := by rfl

@[simp]
theorem mem_pcs_iff [DecidableEq P] [DecidableEq S] (φ : Formula P S) (φc : ColoredFormula P S) :
    φc ∈ φ.pcs ↔ ColoredFormula.IsProperColoring .active φ φc := by
  rw [pcs_def, List.mem_toFinset, mem_properColoringList_iff]

theorem pcs_nonempty [DecidableEq P] [DecidableEq S] (φ : Formula P S) : φ.pcs.Nonempty := by
  rcases List.exists_mem_of_ne_nil φ.properColoringList (properColoringList_ne_nil φ) with ⟨φc, h⟩
  exact ⟨φc, (mem_pcs_iff φ φc).mpr ((mem_properColoringList_iff φ φc).mp h)⟩

theorem erase_of_mem_pcs [DecidableEq P] [DecidableEq S] {φ : Formula P S}
    {φc : ColoredFormula P S} (h : φc ∈ φ.pcs) : φc.erase = φ :=
  ((mem_pcs_iff φ φc).mp h).erase_eq

theorem color_of_mem_pcs [DecidableEq P] [DecidableEq S] {φ : Formula P S}
    {φc : ColoredFormula P S} (h : φc ∈ φ.pcs) : φc.color = .active :=
  ((mem_pcs_iff φ φc).mp h).color_eq

theorem isProperlyColored_of_mem_pcs [DecidableEq P] [DecidableEq S] {φ : Formula P S}
    {φc : ColoredFormula P S} (h : φc ∈ φ.pcs) : φc.IsProperlyColored := by
  rw [ColoredFormula.isProperlyColored_iff, erase_of_mem_pcs h]
  exact (mem_pcs_iff φ φc).mp h

end ProperColorings

end Formula

/-! ### Colored Nested Sequents, Saturation, and Proof-Search Steps -/

/-- A labeled standpoint nesting $(s)[\Sigma]_\pi$ of colored formulae. -/
@[ext]
structure ColoredNesting (P : Type u) (S : Type v) where
  /-- Standpoint symbol $s \in \mathcal{S}$ indexing the nesting. -/
  standpoint : S
  /-- Multiset $\Sigma$ of colored formulae inside the nesting. -/
  formulas : Multiset (ColoredFormula P S)
  /-- Positive-integer precisification label $\pi$. -/
  label : ℕ+
  deriving DecidableEq

/-- A colored nested sequent $\Gamma \vdash \Sigma_0, (s_1)[\Sigma_1]_{\pi_1}, \dots,
(s_n)[\Sigma_n]_{\pi_n}$. -/
@[ext]
structure ColoredSequent (P : Type u) (S : Type v) where
  /-- Antecedent sharpening set $\Gamma \subseteq \mathcal{L}_\preceq$. -/
  antecedent : Finset (Sharpening S)
  /-- Root component $\Sigma_0$. -/
  root : Multiset (ColoredFormula P S)
  /-- Ordered list of standpoint nestings $(s_1)[\Sigma_1]_{\pi_1}, \dots, (s_n)[\Sigma_n]_{\pi_n}$.
  -/
  nestings : List (ColoredNesting P S)
  deriving DecidableEq

namespace ColoredSequent

section Operations
variable {P : Type u} {S : Type v}

/-- Initial colored nested sequent $\Gamma \vdash \widetilde{\varphi}$ with empty nesting list. -/
def initial (Γ : Finset (Sharpening S)) (φc : ColoredFormula P S) : ColoredSequent P S :=
  ⟨Γ, {φc}, []⟩

lemma initial_def (Γ : Finset (Sharpening S)) (φc : ColoredFormula P S) :
    initial Γ φc = ⟨Γ, {φc}, []⟩ := by rfl

@[simp] lemma initial_antecedent (Γ : Finset (Sharpening S)) (φc : ColoredFormula P S) :
    (initial Γ φc).antecedent = Γ := by rfl
@[simp] lemma initial_root (Γ : Finset (Sharpening S)) (φc : ColoredFormula P S) :
    (initial Γ φc).root = {φc} := by rfl
@[simp] lemma initial_nestings (Γ : Finset (Sharpening S)) (φc : ColoredFormula P S) :
    (initial Γ φc).nestings = [] := by rfl

/-- Component $\Sigma_i$ ($0 \le i \le n$) of `Φ`, where `0` is `Φ.root` and `j.succ` is the
`j`-th nesting. -/
def component (Φ : ColoredSequent P S) (i : Fin (Φ.nestings.length + 1)) :
    Multiset (ColoredFormula P S) :=
  Fin.cases Φ.root (fun j ↦ (Φ.nestings.get j).formulas) i

lemma component_def (Φ : ColoredSequent P S) (i : Fin (Φ.nestings.length + 1)) :
    Φ.component i = Fin.cases Φ.root (fun j ↦ (Φ.nestings.get j).formulas) i := by rfl

@[simp]
lemma component_zero (Φ : ColoredSequent P S) : Φ.component 0 = Φ.root := by
  rw [component_def, Fin.cases_zero]

@[simp]
lemma component_succ (Φ : ColoredSequent P S) (j : Fin Φ.nestings.length) :
    Φ.component j.succ = (Φ.nestings.get j).formulas := by
  rw [component_def, Fin.cases_succ]

/-- Fresh label strictly exceeding all labels currently occurring in `Φ.nestings`. -/
def freshLabel (Φ : ColoredSequent P S) : ℕ+ :=
  ⟨(Φ.nestings.map fun N ↦ (N.label : ℕ)).foldr max 0 + 1, Nat.succ_pos _⟩

lemma freshLabel_def (Φ : ColoredSequent P S) :
    Φ.freshLabel =
      ⟨(Φ.nestings.map fun N ↦ (N.label : ℕ)).foldr max 0 + 1, Nat.succ_pos _⟩ := by rfl

private lemma le_foldr_max_of_mem :
    ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs → x ≤ xs.foldr max 0
  | [], _, h => by cases h
  | y :: ys, x, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact Nat.le_max_left x (ys.foldr max 0)
    · exact (le_foldr_max_of_mem hmem).trans (Nat.le_max_right y (ys.foldr max 0))

theorem ne_freshLabel_of_mem {Φ : ColoredSequent P S} {N : ColoredNesting P S}
    (hN : N ∈ Φ.nestings) : N.label ≠ Φ.freshLabel := by
  intro heq
  have hle : (N.label : ℕ) ≤ (Φ.nestings.map fun M ↦ (M.label : ℕ)).foldr max 0 :=
    le_foldr_max_of_mem (List.mem_map_of_mem hN)
  have hval : (N.label : ℕ) = (Φ.freshLabel : ℕ) := congrArg Subtype.val heq
  rw [freshLabel_def] at hval
  change (N.label : ℕ) = (Φ.nestings.map fun M ↦ (M.label : ℕ)).foldr max 0 + 1 at hval
  omega

/-- Adds a multiset `Δ` of colored formulae to component `i` of `Φ`. -/
def addFormulas (Φ : ColoredSequent P S) (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (ColoredFormula P S)) : ColoredSequent P S :=
  Fin.cases ⟨Φ.antecedent, Δ + Φ.root, Φ.nestings⟩
    (fun j ↦
      let N := Φ.nestings.get j
      ⟨Φ.antecedent, Φ.root, Φ.nestings.set j.1 ⟨N.standpoint, Δ + N.formulas, N.label⟩⟩) i

lemma addFormulas_def (Φ : ColoredSequent P S) (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (ColoredFormula P S)) :
    Φ.addFormulas i Δ =
      Fin.cases ⟨Φ.antecedent, Δ + Φ.root, Φ.nestings⟩
        (fun j ↦
          let N := Φ.nestings.get j
          ⟨Φ.antecedent, Φ.root, Φ.nestings.set j.1 ⟨N.standpoint, Δ + N.formulas, N.label⟩⟩)
        i := by rfl

@[simp]
lemma addFormulas_zero (Φ : ColoredSequent P S) (Δ : Multiset (ColoredFormula P S)) :
    Φ.addFormulas 0 Δ = ⟨Φ.antecedent, Δ + Φ.root, Φ.nestings⟩ := by
  rw [addFormulas_def, Fin.cases_zero]

@[simp]
lemma addFormulas_succ (Φ : ColoredSequent P S) (j : Fin Φ.nestings.length)
    (Δ : Multiset (ColoredFormula P S)) :
    Φ.addFormulas j.succ Δ =
      ⟨Φ.antecedent, Φ.root,
        Φ.nestings.set j.1
          ⟨(Φ.nestings.get j).standpoint, Δ + (Φ.nestings.get j).formulas,
            (Φ.nestings.get j).label⟩⟩ := by
  rw [addFormulas_def, Fin.cases_succ]

@[simp]
lemma addFormulas_antecedent (Φ : ColoredSequent P S) (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (ColoredFormula P S)) :
    (Φ.addFormulas i Δ).antecedent = Φ.antecedent := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

@[simp]
lemma length_nestings_addFormulas (Φ : ColoredSequent P S) (i : Fin (Φ.nestings.length + 1))
    (Δ : Multiset (ColoredFormula P S)) :
    (Φ.addFormulas i Δ).nestings.length = Φ.nestings.length := by
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

/-- Appends a fresh nesting $(s)[\Delta]_{\pi'}$ at the end of `Φ.nestings`. -/
def appendNesting (Φ : ColoredSequent P S) (s : S) (Δ : Multiset (ColoredFormula P S))
    (π' : ℕ+) : ColoredSequent P S :=
  ⟨Φ.antecedent, Φ.root, Φ.nestings ++ [⟨s, Δ, π'⟩]⟩

lemma appendNesting_def (Φ : ColoredSequent P S) (s : S) (Δ : Multiset (ColoredFormula P S))
    (π' : ℕ+) :
    Φ.appendNesting s Δ π' = ⟨Φ.antecedent, Φ.root, Φ.nestings ++ [⟨s, Δ, π'⟩]⟩ := by rfl

@[simp]
lemma appendNesting_antecedent (Φ : ColoredSequent P S) (s : S)
    (Δ : Multiset (ColoredFormula P S)) (π' : ℕ+) :
    (Φ.appendNesting s Δ π').antecedent = Φ.antecedent := by rfl

@[simp]
lemma appendNesting_root (Φ : ColoredSequent P S) (s : S)
    (Δ : Multiset (ColoredFormula P S)) (π' : ℕ+) :
    (Φ.appendNesting s Δ π').root = Φ.root := by rfl

@[simp]
lemma appendNesting_nestings (Φ : ColoredSequent P S) (s : S)
    (Δ : Multiset (ColoredFormula P S)) (π' : ℕ+) :
    (Φ.appendNesting s Δ π').nestings = Φ.nestings ++ [⟨s, Δ, π'⟩] := by rfl

/-- Every formula in every component of `Φ` is properly colored. -/
def ProperlyColored (Φ : ColoredSequent P S) : Prop :=
  ∀ (i : Fin (Φ.nestings.length + 1)) (ψc : ColoredFormula P S),
    ψc ∈ Φ.component i → ψc.IsProperlyColored

lemma properlyColored_def (Φ : ColoredSequent P S) :
    Φ.ProperlyColored =
      ∀ (i : Fin (Φ.nestings.length + 1)) (ψc : ColoredFormula P S),
        ψc ∈ Φ.component i → ψc.IsProperlyColored := by rfl

@[simp]
lemma properlyColored_iff (Φ : ColoredSequent P S) :
    Φ.ProperlyColored ↔
      ∀ (i : Fin (Φ.nestings.length + 1)) (ψc : ColoredFormula P S),
        ψc ∈ Φ.component i → ψc.IsProperlyColored := by rfl

/-- Active atomic clash condition ($p^\circ, \neg p^\circ \in \Sigma_i$ for some component $i$). -/
def HasActiveClash (Φ : ColoredSequent P S) : Prop :=
  ∃ (i : Fin (Φ.nestings.length + 1)) (p : P),
    ColoredFormula.atom p .active ∈ Φ.component i ∧
      ColoredFormula.negAtom p .active ∈ Φ.component i

lemma hasActiveClash_def (Φ : ColoredSequent P S) :
    Φ.HasActiveClash =
      ∃ (i : Fin (Φ.nestings.length + 1)) (p : P),
        ColoredFormula.atom p .active ∈ Φ.component i ∧
          ColoredFormula.negAtom p .active ∈ Φ.component i := by rfl

@[simp]
lemma hasActiveClash_iff (Φ : ColoredSequent P S) :
    Φ.HasActiveClash ↔
      ∃ (i : Fin (Φ.nestings.length + 1)) (p : P),
        ColoredFormula.atom p .active ∈ Φ.component i ∧
          ColoredFormula.negAtom p .active ∈ Φ.component i := by rfl

/-- Saturation of a colored nested sequent across all seven saturation conditions (`id`, `or`,
`and`, `dia`, `diaStar`, `box`, and `ns`). -/
def IsSaturated (star : S) (Φ : ColoredSequent P S) : Prop :=
  (∀ (i : Fin (Φ.nestings.length + 1)) (p : P),
    ColoredFormula.atom p .active ∈ Φ.component i →
      ColoredFormula.negAtom p .active ∉ Φ.component i) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (φc ψc : ColoredFormula P S),
    ColoredFormula.or φc ψc .active ∈ Φ.component i →
      φc ∈ Φ.component i ∧ ψc ∈ Φ.component i) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (φc ψc : ColoredFormula P S),
    ColoredFormula.and φc ψc .active ∈ Φ.component i →
      (φc.color = .active ∧ φc ∈ Φ.component i) ∨
        (ψc.color = .active ∧ ψc ∈ Φ.component i)) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (s : S) (φc : ColoredFormula P S)
      (j : Fin Φ.nestings.length),
    ColoredFormula.dia s φc .active ∈ Φ.component i →
      (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
        s = star ∨ ReachInGamma Φ.antecedent star s) →
      φc ∈ (Φ.nestings.get j).formulas) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (φc : ColoredFormula P S),
    ColoredFormula.dia star φc .active ∈ Φ.component i → φc ∈ Φ.root) ∧
  (∀ (i : Fin (Φ.nestings.length + 1)) (s : S) (φc : ColoredFormula P S),
    ColoredFormula.box s φc .active ∈ Φ.component i →
      ∃ j : Fin Φ.nestings.length,
        (Φ.nestings.get j).standpoint = s ∧ φc ∈ (Φ.nestings.get j).formulas) ∧
  (∀ s : S, ∃ j : Fin Φ.nestings.length, (Φ.nestings.get j).standpoint = s)

lemma isSaturated_def (star : S) (Φ : ColoredSequent P S) :
    Φ.IsSaturated star =
      ((∀ (i : Fin (Φ.nestings.length + 1)) (p : P),
        ColoredFormula.atom p .active ∈ Φ.component i →
          ColoredFormula.negAtom p .active ∉ Φ.component i) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (φc ψc : ColoredFormula P S),
        ColoredFormula.or φc ψc .active ∈ Φ.component i →
          φc ∈ Φ.component i ∧ ψc ∈ Φ.component i) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (φc ψc : ColoredFormula P S),
        ColoredFormula.and φc ψc .active ∈ Φ.component i →
          (φc.color = .active ∧ φc ∈ Φ.component i) ∨
            (ψc.color = .active ∧ ψc ∈ Φ.component i)) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (s : S) (φc : ColoredFormula P S)
          (j : Fin Φ.nestings.length),
        ColoredFormula.dia s φc .active ∈ Φ.component i →
          (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
            s = star ∨ ReachInGamma Φ.antecedent star s) →
          φc ∈ (Φ.nestings.get j).formulas) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (φc : ColoredFormula P S),
        ColoredFormula.dia star φc .active ∈ Φ.component i → φc ∈ Φ.root) ∧
      (∀ (i : Fin (Φ.nestings.length + 1)) (s : S) (φc : ColoredFormula P S),
        ColoredFormula.box s φc .active ∈ Φ.component i →
          ∃ j : Fin Φ.nestings.length,
            (Φ.nestings.get j).standpoint = s ∧ φc ∈ (Φ.nestings.get j).formulas) ∧
      (∀ s : S, ∃ j : Fin Φ.nestings.length, (Φ.nestings.get j).standpoint = s)) := by rfl

theorem IsSaturated.not_hasActiveClash {star : S} {Φ : ColoredSequent P S}
    (hsat : Φ.IsSaturated star) : ¬ Φ.HasActiveClash := by
  rw [isSaturated_def] at hsat
  rintro ⟨i, p, hp, hnp⟩
  exact hsat.1 i p hp hnp

end Operations

/-! ### Counter-Model Extraction on Saturated Colored Sequents -/

section CounterModel
variable {P : Type u} {S : Type v}

private lemma preceqStar_trans {Γ : Finset (Sharpening S)} {star a b c : S}
    (h₁ : ReachInGamma Γ a b ∨ b = star ∨ ReachInGamma Γ star b)
    (h₂ : ReachInGamma Γ b c ∨ c = star ∨ ReachInGamma Γ star c) :
    ReachInGamma Γ a c ∨ c = star ∨ ReachInGamma Γ star c := by
  rcases h₁ with hab | rfl | hsb
  · rcases h₂ with hbc | rfl | hsc
    · exact Or.inl (hab.trans hbc)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hsc)
  · rcases h₂ with hbc | rfl | hsc
    · exact Or.inr (Or.inr hbc)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hsc)
  · rcases h₂ with hbc | rfl | hsc
    · exact Or.inr (Or.inr (hsb.trans hbc))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr hsc)

/-- Finite standpoint counter-model $\mathcal{M} = \langle \Pi, \sigma, \delta \rangle$ over
`Fin (Φ.nestings.length + 1)` extracted from a saturated colored sequent `Φ`. -/
def counterModel (star : S) (Φ : ColoredSequent P S) (hsat : Φ.IsSaturated star) :
    StandpointModel P S star (Fin (Φ.nestings.length + 1)) where
  standpoints s :=
    {π | s = star ∨
      ∃ j : Fin Φ.nestings.length, π = j.succ ∧
        (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
          s = star ∨ ReachInGamma Φ.antecedent star s)}
  val p := {π | ColoredFormula.atom p .active ∉ Φ.component π}
  standpoints_nonempty s := by
    have hns := ((isSaturated_def star Φ).mp hsat).2.2.2.2.2.2 s
    rcases hns with ⟨j, hj⟩
    refine ⟨j.succ, Or.inr ⟨j, rfl, Or.inl ?_⟩⟩
    rw [hj]
    exact .refl s
  universal_eq_univ := by
    ext π
    simp

lemma counterModel_standpoints (star : S) (Φ : ColoredSequent P S)
    (hsat : Φ.IsSaturated star) (s : S) :
    (Φ.counterModel star hsat).standpoints s =
      {π | s = star ∨
        ∃ j : Fin Φ.nestings.length, π = j.succ ∧
          (ReachInGamma Φ.antecedent (Φ.nestings.get j).standpoint s ∨
            s = star ∨ ReachInGamma Φ.antecedent star s)} := by rfl

lemma counterModel_val (star : S) (Φ : ColoredSequent P S)
    (hsat : Φ.IsSaturated star) (p : P) :
    (Φ.counterModel star hsat).val p =
      {π | ColoredFormula.atom p .active ∉ Φ.component π} := by rfl

/-- The extracted counter-model satisfies `Φ.antecedent` whenever no sharpening statement in
`Φ.antecedent` maps `star` to a non-`star` standpoint. -/
theorem counterModel_satisfiesAntecedent {star : S} {Φ : ColoredSequent P S}
    (hsat : Φ.IsSaturated star) (hΓ : ∀ γ ∈ Φ.antecedent, γ.lhs = star → γ.rhs = star) :
    (Φ.counterModel star hsat).SatisfiesAntecedent Φ.antecedent := by
  intro γ hγ π hπ
  rw [counterModel_standpoints] at hπ ⊢
  rcases hπ with hstar | ⟨j, rfl, hrel⟩
  · exact Or.inl (hΓ γ hγ hstar)
  · exact Or.inr ⟨j, rfl, preceqStar_trans hrel (Or.inl (.step hγ))⟩

/-- Every properly colored formula occurring in component `i` of a saturated colored sequent `Φ`
has its erasure falsified at precisification `i` of `Φ.counterModel`. -/
theorem not_satisfies_counterModel {star : S} {Φ : ColoredSequent P S}
    (hsat : Φ.IsSaturated star) (hprop : Φ.ProperlyColored) :
    ∀ (i : Fin (Φ.nestings.length + 1)) (ψc : ColoredFormula P S),
      ψc ∈ Φ.component i → ¬ ψc.erase.Satisfies (Φ.counterModel star hsat) i := by
  have hsat' := (isSaturated_def star Φ).mp hsat
  rcases hsat' with ⟨hid, hor, hand, hdia, hdiaStar, hbox, _⟩
  intro i ψc
  induction ψc generalizing i with
  | atom p c =>
    intro hmem
    have hc : c = .active := ((properlyColored_iff Φ).mp hprop i _ hmem).color_eq_active
    subst hc
    simp [counterModel_val, hmem]
  | negAtom p c =>
    intro hmem
    have hc : c = .active := ((properlyColored_iff Φ).mp hprop i _ hmem).color_eq_active
    subst hc
    have hnot : ColoredFormula.atom p .active ∉ Φ.component i := fun hp ↦ hid i p hp hmem
    simp [counterModel_val, hnot]
  | or ac bc c iha ihb =>
    intro hmem
    have hc : c = .active := ((properlyColored_iff Φ).mp hprop i _ hmem).color_eq_active
    subst hc
    rcases hor i ac bc hmem with ⟨hma, hmb⟩
    simp only [ColoredFormula.erase_or, Formula.satisfies_or, not_or]
    exact ⟨iha i hma, ihb i hmb⟩
  | and ac bc c iha ihb =>
    intro hmem
    have hc : c = .active := ((properlyColored_iff Φ).mp hprop i _ hmem).color_eq_active
    subst hc
    simp only [ColoredFormula.erase_and, Formula.satisfies_and, not_and_or]
    rcases hand i ac bc hmem with ⟨_, hma⟩ | ⟨_, hmb⟩
    · exact Or.inl (iha i hma)
    · exact Or.inr (ihb i hmb)
  | box s ac c ih =>
    intro hmem
    have hc : c = .active := ((properlyColored_iff Φ).mp hprop i _ hmem).color_eq_active
    subst hc
    rcases hbox i s ac hmem with ⟨j, hjs, hmac⟩
    simp only [ColoredFormula.erase_box, Formula.satisfies_box, not_forall]
    refine ⟨j.succ, ?_, ?_⟩
    · rw [counterModel_standpoints]
      refine Or.inr ⟨j, rfl, Or.inl ?_⟩
      rw [hjs]
      exact .refl s
    · exact ih j.succ (by simpa using hmac)
  | dia s ac c ih =>
    intro hmem
    have hc : c = .active := ((properlyColored_iff Φ).mp hprop i _ hmem).color_eq_active
    subst hc
    simp only [ColoredFormula.erase_dia, Formula.satisfies_dia]
    rintro ⟨π', hπ', hsatπ'⟩
    rw [counterModel_standpoints] at hπ'
    rcases hπ' with rfl | ⟨j, rfl, hrel⟩
    · refine Fin.cases ?_ ?_ π' hsatπ'
      · exact ih 0 (by simpa using hdiaStar i ac hmem)
      · intro j
        exact ih j.succ (by simpa using hdia i s ac j hmem (Or.inr (Or.inl rfl)))
    · exact ih j.succ (by simpa using hdia i s ac j hmem hrel) hsatπ'

end CounterModel

end ColoredSequent

/-! ### Counter-Model Construction Example -/

/-- Standpoint vocabulary $\{\star, s, s'\}$ for the counter-model construction example. -/
inductive Example4Standpoint : Type where
  /-- Universal standpoint $\star$. -/
  | star : Example4Standpoint
  /-- Sharper standpoint $s$. -/
  | s : Example4Standpoint
  /-- Coarser standpoint $s'$. -/
  | sPrime : Example4Standpoint
  deriving DecidableEq

instance instFintypeExample4Standpoint : Fintype Example4Standpoint where
  elems := {.star, .s, .sPrime}
  complete x := by cases x <;> simp

/-- Invalid standpoint implication $s \preceq s' \vdash \Box_{s'} p \lor \Diamond_s \neg p$. -/
def example4Implication : StandpointImplication Unit Example4Standpoint :=
  ⟨{⟨.s, .sPrime⟩}, .or (.box .sPrime (.atom ())) (.dia .s (.negAtom ()))⟩

lemma example4Implication_def :
    example4Implication =
      ⟨{⟨.s, .sPrime⟩}, .or (.box .sPrime (.atom ())) (.dia .s (.negAtom ()))⟩ := by rfl

private abbrev ex4BoxP : ColoredFormula Unit Example4Standpoint :=
  .box .sPrime (.atom () .active) .active

private abbrev ex4DiaNegP : ColoredFormula Unit Example4Standpoint :=
  .dia .s (.negAtom () .active) .active

private abbrev ex4Phi : ColoredFormula Unit Example4Standpoint :=
  .or ex4BoxP ex4DiaNegP .active

/-- Saturated colored nested sequent
$s \preceq s' \vdash \varphi, \Box_{s'} p, \Diamond_s \neg p, (s')[p]_{\pi_1},
(s)[\neg p]_{\pi_2}, (\star)[\emptyset]_{\pi_3}$ obtained at the top of the failed thread. -/
def example4SaturatedSequent : ColoredSequent Unit Example4Standpoint :=
  ⟨{⟨.s, .sPrime⟩},
    ex4Phi ::ₘ ex4BoxP ::ₘ {ex4DiaNegP},
    [⟨.sPrime, {.atom () .active}, ⟨1, Nat.succ_pos 0⟩⟩,
     ⟨.s, {.negAtom () .active}, ⟨2, Nat.succ_pos 1⟩⟩,
     ⟨.star, 0, ⟨3, Nat.succ_pos 2⟩⟩]⟩

private lemma reach_example4_eq {a b : Example4Standpoint}
    (hr : ReachInGamma ({⟨.s, .sPrime⟩} : Finset (Sharpening Example4Standpoint)) a b)
    (ha : a ≠ .s) : b = a := by
  induction hr with
  | refl _ => rfl
  | step hγ => rw [Finset.mem_singleton] at hγ; subst hγ; exact absurd rfl ha
  | trans _ _ ih₁ ih₂ => have h₁ := ih₁ ha; subst h₁; exact ih₂ ha

private lemma ex4_comp_zero :
    example4SaturatedSequent.component 0 = ex4Phi ::ₘ ex4BoxP ::ₘ {ex4DiaNegP} := by
  rfl

private lemma ex4_comp_one :
    example4SaturatedSequent.component 1 = {.atom () .active} := by
  rfl

private lemma ex4_comp_two :
    example4SaturatedSequent.component 2 = {.negAtom () .active} := by
  rfl

private lemma ex4_comp_three :
    example4SaturatedSequent.component 3 = 0 := by
  rfl

/-- The colored nested sequent `example4SaturatedSequent` satisfies all seven saturation conditions.
-/
theorem example4SaturatedSequent_isSaturated :
    example4SaturatedSequent.IsSaturated .star := by
  rw [ColoredSequent.isSaturated_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i p hp hnp
    rcases p with ⟨⟩
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · change _ ∈ example4SaturatedSequent.component 0 at hp
      rw [ex4_comp_zero] at hp; simp at hp
    · change _ ∈ example4SaturatedSequent.component 1 at hnp
      rw [ex4_comp_one] at hnp; simp at hnp
    · change _ ∈ example4SaturatedSequent.component 2 at hp
      rw [ex4_comp_two] at hp; simp at hp
    · change _ ∈ example4SaturatedSequent.component 3 at hp
      rw [ex4_comp_three] at hp; simp at hp
    · change n + 4 < 4 at hi; omega
  · intro i φc ψc hmem
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · change _ ∈ example4SaturatedSequent.component 0 at hmem
      change _ ∈ example4SaturatedSequent.component 0 ∧ _ ∈ example4SaturatedSequent.component 0
      rw [ex4_comp_zero] at hmem ⊢
      rcases Multiset.mem_cons.mp hmem with h1 | hmem
      · injection h1 with hφ hψ _
        subst hφ; subst hψ; simp
      · rcases Multiset.mem_cons.mp hmem with h2 | hmem
        · cases h2
        · cases Multiset.mem_singleton.mp hmem
    · change _ ∈ example4SaturatedSequent.component 1 at hmem
      rw [ex4_comp_one] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 2 at hmem
      rw [ex4_comp_two] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 3 at hmem
      rw [ex4_comp_three] at hmem; simp at hmem
    · change n + 4 < 4 at hi; omega
  · intro i φc ψc hmem
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · change _ ∈ example4SaturatedSequent.component 0 at hmem
      rw [ex4_comp_zero] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 1 at hmem
      rw [ex4_comp_one] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 2 at hmem
      rw [ex4_comp_two] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 3 at hmem
      rw [ex4_comp_three] at hmem; simp at hmem
    · change n + 4 < 4 at hi; omega
  · intro i st φc j hmem hrel
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · change _ ∈ example4SaturatedSequent.component 0 at hmem
      rw [ex4_comp_zero] at hmem
      rcases Multiset.mem_cons.mp hmem with h1 | hmem
      · cases h1
      · rcases Multiset.mem_cons.mp hmem with h2 | hmem
        · cases h2
        · injection Multiset.mem_singleton.mp hmem with hst hφ _
          subst hst; subst hφ
          rcases j with ⟨_ | _ | _ | m, hj⟩
          · change ReachInGamma _ Example4Standpoint.sPrime .s ∨ _ at hrel
            rcases hrel with hr | hst | hr
            · exact absurd (reach_example4_eq hr (by decide)) (by decide)
            · cases hst
            · exact absurd (reach_example4_eq hr (by decide)) (by decide)
          · simp [example4SaturatedSequent]
          · change ReachInGamma _ Example4Standpoint.star .s ∨ _ at hrel
            rcases hrel with hr | hst | hr
            · exact absurd (reach_example4_eq hr (by decide)) (by decide)
            · cases hst
            · exact absurd (reach_example4_eq hr (by decide)) (by decide)
          · change m + 3 < 3 at hj; omega
    · change _ ∈ example4SaturatedSequent.component 1 at hmem
      rw [ex4_comp_one] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 2 at hmem
      rw [ex4_comp_two] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 3 at hmem
      rw [ex4_comp_three] at hmem; simp at hmem
    · change n + 4 < 4 at hi; omega
  · intro i φc hmem
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · change _ ∈ example4SaturatedSequent.component 0 at hmem
      rw [ex4_comp_zero] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 1 at hmem
      rw [ex4_comp_one] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 2 at hmem
      rw [ex4_comp_two] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 3 at hmem
      rw [ex4_comp_three] at hmem; simp at hmem
    · change n + 4 < 4 at hi; omega
  · intro i st φc hmem
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · change _ ∈ example4SaturatedSequent.component 0 at hmem
      rw [ex4_comp_zero] at hmem
      rcases Multiset.mem_cons.mp hmem with h1 | hmem
      · cases h1
      · rcases Multiset.mem_cons.mp hmem with h2 | hmem
        · injection h2 with hst hφ _
          subst hst; subst hφ
          exact ⟨⟨0, by decide⟩, rfl, by simp [example4SaturatedSequent]⟩
        · cases Multiset.mem_singleton.mp hmem
    · change _ ∈ example4SaturatedSequent.component 1 at hmem
      rw [ex4_comp_one] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 2 at hmem
      rw [ex4_comp_two] at hmem; simp at hmem
    · change _ ∈ example4SaturatedSequent.component 3 at hmem
      rw [ex4_comp_three] at hmem; simp at hmem
    · change n + 4 < 4 at hi; omega
  · intro st; cases st with
    | sPrime => exact ⟨⟨0, by decide⟩, rfl⟩
    | s => exact ⟨⟨1, by decide⟩, rfl⟩
    | star => exact ⟨⟨2, by decide⟩, rfl⟩

/-- The counter-model extracted from `example4SaturatedSequent` falsifies
$\Box_{s'} p \lor \Diamond_s \neg p$ at root precisification `0`. -/
theorem example4_not_satisfies_counterModel :
    ¬ example4Implication.succedent.Satisfies
        (example4SaturatedSequent.counterModel .star example4SaturatedSequent_isSaturated) 0 := by
  have hprop : example4SaturatedSequent.ProperlyColored := by
    rw [ColoredSequent.properlyColored_iff]
    intro i ψc hmem
    rcases i with ⟨_ | _ | _ | _ | n, hi⟩
    · change ψc ∈ example4SaturatedSequent.component 0 at hmem
      rw [ex4_comp_zero] at hmem
      rcases Multiset.mem_cons.mp hmem with rfl | hmem
      · exact .or .active (.box .active Example4Standpoint.sPrime (.atom .active ()))
          (.dia .active Example4Standpoint.s (.negAtom .active ()))
      · rcases Multiset.mem_cons.mp hmem with rfl | hmem
        · exact .box .active Example4Standpoint.sPrime (.atom .active ())
        · rw [Multiset.mem_singleton.mp hmem]
          exact .dia .active Example4Standpoint.s (.negAtom .active ())
    · change ψc ∈ example4SaturatedSequent.component 1 at hmem
      rw [ex4_comp_one] at hmem
      rw [Multiset.mem_singleton.mp hmem]; exact .atom .active ()
    · change ψc ∈ example4SaturatedSequent.component 2 at hmem
      rw [ex4_comp_two] at hmem
      rw [Multiset.mem_singleton.mp hmem]; exact .negAtom .active ()
    · change ψc ∈ example4SaturatedSequent.component 3 at hmem
      rw [ex4_comp_three] at hmem; simp at hmem
    · change n + 4 < 4 at hi; omega
  have hmem : ex4Phi ∈ example4SaturatedSequent.component 0 := by
    rw [ex4_comp_zero]; simp
  simpa [example4Implication_def] using
    example4SaturatedSequent.not_satisfies_counterModel example4SaturatedSequent_isSaturated
      hprop 0 ex4Phi hmem

/-- `example4Implication` is invalid: no standpoint model validates
$s \preceq s' \vdash \Box_{s'} p \lor \Diamond_s \neg p$ across all models. -/
theorem example4_not_valid : ¬ example4Implication.Valid .star := by
  intro hvalid
  have hAnt :
      (example4SaturatedSequent.counterModel .star
        example4SaturatedSequent_isSaturated).SatisfiesAntecedent
        example4Implication.antecedent := by
    refine example4SaturatedSequent.counterModel_satisfiesAntecedent
      example4SaturatedSequent_isSaturated ?_
    intro γ hγ hstar
    simp only [example4SaturatedSequent, Finset.mem_singleton] at hγ
    subst hγ; cases hstar
  exact example4_not_satisfies_counterModel (hvalid _ _ 0 hAnt)

end Papers.arxiv_2205_02749
