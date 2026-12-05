module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouko Väänänen, "An atom's worth of
   anonymity", arXiv:2210.07834 (v1), https://arxiv.org/abs/2210.07834. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.TeamSemantics.FirstOrder

/-!
# Anonymity Atoms, Examples, and $k$-Anonymity Atoms

Formalization under standard Lean axioms of Sections 1–3 (definitions, structural properties,
concrete database and counterexample teams, logical examples, and $k$-anonymity atoms) of
Jouko Väänänen, *"An atom's worth of anonymity"* (`arXiv:2210.07834v1`):

1. **Anonymity Atoms and Structural Properties**: pair representations `AnonAtom` and
   `SetAnonAtom` with team satisfaction `Team.ModelsAnonAtom` and `Team.ModelsSetAnonAtom`,
   empty-team and full-team characterizations (`modelsAnon_empty`, `modelsAnon_univ_iff`,
   `modelsAnon_univ`), binary and arbitrary union closure (`modelsAnon_union`,
   `modelsAnon_iUnion`), failure of downward and upward closure
   (`exists_not_downward_closed_modelsAnon`, `exists_not_upward_closed_modelsAnon`), strong denial
   of dependence (`modelsAnon_not_modelsDep`), separation from independence
   (`exists_modelsIndep_not_modelsAnon`), and Galliani's inclusion-logic definability
   (`teamModels_anonInclusionFormula_iff`).
2. **Database Teams, Counterexamples, and Team-Logic Examples**: the six-row database team
   (`Table1Attr`, `Table1Val`, `table1Row1`–`table1Row6`, `table1Team`) contrasting anonymity and
   dependence, the four-row Boolean team (`table2Row0`–`table2Row3`, `table2Team`) establishing
   failure of transitivity (`exists_modelsAnon_not_trans`), and team-logic characterizations of
   guarded implication (`example1_imp_modelsAnon_iff`, `example1_imp_modelsAnon_iff_empty`,
   `example1_imp_modelsAnon_subset`, `exists_subset_modelsAnon_not_imp`,
   `example1_tensor_modelsAnon_iff`) and lax existential
   attribute updates (`example2_ex_and_modelsAnon_iff`).
3. **$k$-Anonymity Atoms**: tuple and finite-set $k$-anonymity atoms (`KAnonAtom`,
   `KAnonAtom.IsSimple`, `Team.ModelsKAnonAtom`, `SetKAnonAtom`, `SetKAnonAtom.IsSimple`,
   `Team.ModelsSetKAnonAtom`), specializations at $k = 1, 2$ (`modelsKAnon_one`,
   `modelsKAnon_two_iff_modelsAnon`), separation from the alternative non-equal fiber count
   condition (`exists_modelsKAnon_ne_other_fiber_count`), counterexample to the literal chain
   formula (`exists_literal_chain_not_modelsKAnon`), and the sharp $k$-tuple existential
   equivalence (`modelsKAnon_iff_exists_tuple`).

## Main declarations

- `AnonAtom`, `Team.ModelsAnonAtom`, `SetAnonAtom`, `Team.ModelsSetAnonAtom`.
- `modelsAnon_empty`, `modelsAnon_univ_iff`, `modelsAnon_univ`, `modelsAnon_union`,
  `modelsAnon_iUnion`, `exists_not_downward_closed_modelsAnon`,
  `exists_not_upward_closed_modelsAnon`, `modelsAnon_not_modelsDep`,
  `exists_modelsIndep_not_modelsAnon`, `teamModels_anonInclusionFormula_iff`.
- `Table1Attr`, `Table1Val`, `table1Team`, `table1_modelsAnon_hometown_salary_surname`,
  `table1_modelsDep_surname`, `table1_not_modelsAnon_surname`.
- `table2Team`, `table2_modelsAnon_xy`, `table2_modelsAnon_yz`, `table2_eq_xz`,
  `table2_not_modelsAnon_xz`, `exists_modelsAnon_not_trans`.
- `example1_imp_modelsAnon_iff`, `example1_imp_modelsAnon_iff_empty`,
  `example1_imp_modelsAnon_subset`, `exists_subset_modelsAnon_not_imp`,
  `example1_tensor_modelsAnon_iff`, `example2_ex_and_modelsAnon_iff`.
- `KAnonAtom`, `KAnonAtom.IsSimple`, `Team.ModelsKAnonAtom`, `SetKAnonAtom`,
  `SetKAnonAtom.IsSimple`, `Team.ModelsSetKAnonAtom`, `modelsKAnon_one`,
  `modelsKAnon_two_iff_modelsAnon`, `exists_modelsKAnon_ne_other_fiber_count`,
  `exists_literal_chain_not_modelsKAnon`, `modelsKAnon_iff_exists_tuple`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.07834v1`):
- Section 1, Definition 1: `AnonAtom`, `Team.ModelsAnonAtom`,
  `team_modelsAnonAtom_iff`, `SetAnonAtom`, `Team.ModelsSetAnonAtom`, `team_modelsSetAnonAtom_iff`.
- Section 1, basic properties: `modelsAnon_empty`, `modelsAnon_univ_iff`, `modelsAnon_univ`,
  `modelsAnon_union`, `modelsAnon_iUnion`, `exists_not_downward_closed_modelsAnon`,
  `exists_not_upward_closed_modelsAnon`, `modelsAnon_not_modelsDep`,
  `exists_modelsIndep_not_modelsAnon`, `teamModels_anonInclusionFormula_iff`.
- Section 1, Table 1: `Table1Attr`, `Table1Val`, `table1Row1`, `table1Row2`,
  `table1Row3`, `table1Row4`, `table1Row5`, `table1Row6`, `table1Team`,
  `table1_modelsAnon_hometown_salary_surname`, `table1_modelsDep_surname`,
  `table1_not_modelsAnon_surname`.
- Section 2, Table 2: `table2Row0`, `table2Row1`, `table2Row2`, `table2Row3`,
  `table2Team`, `table2_modelsAnon_xy`, `table2_modelsAnon_yz`, `table2_eq_xz`,
  `table2_not_modelsAnon_xz`, `exists_modelsAnon_not_trans`.
- Section 2, Example 1: `example1_imp_modelsAnon_iff`, `example1_imp_modelsAnon_iff_empty`,
  `example1_imp_modelsAnon_subset`, `exists_subset_modelsAnon_not_imp`,
  `example1_tensor_modelsAnon_iff`.
- Section 2, Example 2: `example2_ex_and_modelsAnon_iff`.
- Section 3, Definition 3: `KAnonAtom`, `KAnonAtom.IsSimple`,
  `kAnonAtom_isSimple_iff`, `Team.ModelsKAnonAtom`, `team_modelsKAnonAtom_iff`, `SetKAnonAtom`,
  `SetKAnonAtom.IsSimple`, `setKAnonAtom_isSimple_iff`, `Team.ModelsSetKAnonAtom`,
  `team_modelsSetKAnonAtom_iff`, `modelsKAnon_one`, `modelsKAnon_two_iff_modelsAnon`,
  `exists_modelsKAnon_ne_other_fiber_count`, `exists_literal_chain_not_modelsKAnon`,
  `modelsKAnon_iff_exists_tuple`.

## Formalization Notes

One formula discrepancy in `main.tex` (`arXiv:2210.07834v1`),
Section 3, is recorded and resolved:
1. **Section 3, existential characterization of $k$-anonymity (`main.tex:254`)**: In the displayed
   formula
   $\forall s \in X\, \exists s'_1 \dots \exists s'_k \in X \bigwedge_{1 \le i < j \le k}
   (s(x) = s'_i(x) \wedge s'_i(y) \ne s'_j(y))$, placing $s(x) = s'_i(x)$ inside the
   $i < j$ conjunction omits the constraint $s(x) = s'_k(x)$ on the final witness $s'_k$ for
   $k \ge 2$ (`exists_literal_chain_not_modelsKAnon`). Moving $\bigwedge_{1 \le i \le k}
   s(x) = s'_i(x)$ outside the $i < j$ conjunction restores equivalence for all $k \in \mathbb{N}$
   (`modelsKAnon_iff_exists_tuple`).
-/

@[expose] public section

universe u v w u'

namespace Papers.arxiv_2210_07834

open FirstOrder (evalTuple)
open FirstOrder.Language (Term)

section PrivateHelpers

variable {V : Type u} {M : Type v}

private lemma modelsAnon_iff {X : FirstOrder.Team V M} {x y : List V} :
    X.ModelsAnon x y ↔
      ∀ s ∈ X, ∃ s' ∈ X, evalTuple s x = evalTuple s' x ∧ evalTuple s y ≠ evalTuple s' y :=
  Iff.rfl

private lemma modelsDep_iff {X : FirstOrder.Team V M} {x y : List V} :
    X.ModelsDep x y ↔
      ∀ s ∈ X, ∀ s' ∈ X,
        evalTuple s x = evalTuple s' x → evalTuple s y = evalTuple s' y :=
  Iff.rfl

end PrivateHelpers

/-! ### Anonymity Atoms and Basic Properties -/

section AnonAtoms

variable {V : Type u} {M : Type v}

/-- An anonymity atom $x \mathbin{\Upsilon} y$ represented as a pair of finite variable lists. -/
abbrev AnonAtom (V : Type u) : Type u := List V × List V

/-- Team satisfaction $X \models x \mathbin{\Upsilon} y$ of an anonymity atom `a = (x, y)`. -/
def Team.ModelsAnonAtom (X : FirstOrder.Team V M) (a : AnonAtom V) : Prop :=
  X.ModelsAnon a.1 a.2

@[simp, grind =]
lemma team_modelsAnonAtom_iff (X : FirstOrder.Team V M) (a : AnonAtom V) :
    Team.ModelsAnonAtom X a ↔ X.ModelsAnon a.1 a.2 :=
  Iff.rfl

/-- Finite-set anonymity atom $x \mathbin{\Upsilon} y$ over finite variable sets. -/
abbrev SetAnonAtom (V : Type u) : Type u := Finset V × Finset V

/-- Team satisfaction of a finite-set anonymity atom `a = (x, y)`. -/
def Team.ModelsSetAnonAtom (X : FirstOrder.Team V M) (a : SetAnonAtom V) : Prop :=
  X.ModelsAnonSet a.1 a.2

@[simp, grind =]
lemma team_modelsSetAnonAtom_iff (X : FirstOrder.Team V M) (a : SetAnonAtom V) :
    Team.ModelsSetAnonAtom X a ↔ X.ModelsAnonSet a.1 a.2 :=
  Iff.rfl

/-- The empty team satisfies every anonymity atom $x \mathbin{\Upsilon} y$. -/
theorem modelsAnon_empty (x y : List V) : (∅ : FirstOrder.Team V M).ModelsAnon x y :=
  FirstOrder.Team.modelsAnon_empty x y

/-- Characterization of $x \mathbin{\Upsilon} y$ on the full team `Set.univ` over a nonempty
domain `M`: it holds iff `y` contains a variable not in `x` and `M` has at least two elements. -/
theorem modelsAnon_univ_iff [Nonempty M] (x y : List V) :
    FirstOrder.Team.ModelsAnon (Set.univ : FirstOrder.Team V M) x y ↔
      (∃ w ∈ y, w ∉ x) ∧ Nontrivial M := by
  classical
  rw [modelsAnon_iff]
  constructor
  · intro h
    let s₀ : FirstOrder.Assignment V M := fun _ ↦ Classical.arbitrary M
    rcases h s₀ (Set.mem_univ s₀) with ⟨s₁, _, hxeq, hyne⟩
    rcases FirstOrder.evalTuple_ne_iff.mp hyne with ⟨w, hwy, hwne⟩
    refine ⟨⟨w, hwy, fun hwx ↦ hwne (FirstOrder.evalTuple_eq_iff.mp hxeq w hwx)⟩,
      ⟨⟨s₀ w, s₁ w, hwne⟩⟩⟩
  · rintro ⟨⟨w, hwy, hwx⟩, hnt⟩ s _
    rcases exists_pair_ne M with ⟨a, b, hab⟩
    let m₁ : M := if s w = a then b else a
    have hm₁ : s w ≠ m₁ := by
      dsimp only [m₁]
      split_ifs with hsa
      · exact hsa ▸ hab
      · exact hsa
    refine ⟨Function.update s w m₁, Set.mem_univ _, ?_, ?_⟩
    · refine FirstOrder.evalTuple_congr fun v hv ↦ ?_
      have hvw : v ≠ w := fun h ↦ hwx (h ▸ hv)
      exact (Function.update_of_ne hvw m₁ s).symm
    · refine FirstOrder.evalTuple_ne_iff.mpr ⟨w, hwy, ?_⟩
      simpa using hm₁

/-- On a nontrivial domain `M`, the full team `Set.univ` satisfies $x \mathbin{\Upsilon} y$
whenever `y` contains a variable not in `x`. -/
theorem modelsAnon_univ [Nontrivial M] {x y : List V} (h : ∃ w ∈ y, w ∉ x) :
    FirstOrder.Team.ModelsAnon (Set.univ : FirstOrder.Team V M) x y :=
  (modelsAnon_univ_iff x y).mpr ⟨h, ‹Nontrivial M›⟩

/-- Anonymity atoms are closed under binary union of teams. -/
theorem modelsAnon_union {X Y : FirstOrder.Team V M} {x y : List V}
    (hX : X.ModelsAnon x y) (hY : Y.ModelsAnon x y) :
    (X ∪ Y).ModelsAnon x y := by
  rw [modelsAnon_iff] at hX hY ⊢
  intro s hs
  rcases hs with hsX | hsY
  · rcases hX s hsX with ⟨s', hs', hxeq, hyne⟩
    exact ⟨s', Or.inl hs', hxeq, hyne⟩
  · rcases hY s hsY with ⟨s', hs', hxeq, hyne⟩
    exact ⟨s', Or.inr hs', hxeq, hyne⟩

/-- Anonymity atoms are closed under arbitrary indexed unions of teams. -/
theorem modelsAnon_iUnion {ι : Sort*} {X : ι → FirstOrder.Team V M} {x y : List V}
    (h : ∀ i, (X i).ModelsAnon x y) :
    FirstOrder.Team.ModelsAnon (⋃ i, X i) x y :=
  FirstOrder.Team.modelsAnon_iUnion h

/-- Anonymity atoms are not downward closed in general. -/
theorem exists_not_downward_closed_modelsAnon :
    ∃ (X Y : FirstOrder.Team (Fin 2) Bool) (x y : List (Fin 2)),
      Y ⊆ X ∧ X.ModelsAnon x y ∧ ¬ Y.ModelsAnon x y :=
  FirstOrder.Team.exists_not_downward_closed_modelsAnon

/-- Anonymity atoms are not upward closed in general. -/
theorem exists_not_upward_closed_modelsAnon :
    ∃ (X Y : FirstOrder.Team (Fin 2) Bool) (x y : List (Fin 2)),
      X ⊆ Y ∧ X.ModelsAnon x y ∧ ¬ Y.ModelsAnon x y :=
  FirstOrder.Team.exists_not_upward_closed_modelsAnon

/-- On any nonempty team, $x \mathbin{\Upsilon} y$ strongly denies the dependence atom
$\mathrm{dep}(x, y)$. -/
theorem modelsAnon_not_modelsDep {X : FirstOrder.Team V M} {x y : List V}
    (hne : X.Nonempty) (han : X.ModelsAnon x y) : ¬ X.ModelsDep x y :=
  FirstOrder.Team.ModelsAnon.not_modelsDep_of_nonempty hne han

/-- Independence $x \perp y$ does not imply anonymity $x \mathbin{\Upsilon} y$. -/
theorem exists_modelsIndep_not_modelsAnon :
    ∃ (X : FirstOrder.Team (Fin 2) Bool) (x y : List (Fin 2)),
      X.ModelsIndep x y ∧ ¬ X.ModelsAnon x y :=
  FirstOrder.Team.exists_modelsIndep_not_modelsAnon

/-- Galliani's inclusion-logic definability of the anonymity atom: for a duplicate-free tuple `u`
of fresh variables of the same length as `y` disjoint from `x` and `y`, a team satisfies
$\exists u (\neg(u = y) \wedge x u \subseteq x y)$ iff it satisfies $x \mathbin{\Upsilon} y$. -/
theorem teamModels_anonInclusionFormula_iff {L : FirstOrder.Language.{w, u'}}
    {M : Type v} [L.Structure M] {x y u : List V}
    (hlen : u.length = y.length) (hnodup : u.Nodup)
    (hux : ∀ w ∈ u, w ∉ x) (huy : ∀ w ∈ u, w ∉ y) (X : FirstOrder.Team V M) :
    FirstOrder.Language.TeamFormula.TeamModels X
      (FirstOrder.Language.TeamFormula.anonInclusionFormula (L := L) x y u) ↔
      X.ModelsAnon x y :=
  FirstOrder.Language.TeamFormula.teamModels_anonInclusionFormula_iff hlen hnodup hux huy X

end AnonAtoms

/-! ### Database Teams, Transitivity Counterexample, and Logical Examples -/

section TablesAndExamples

/-- Attributes of the six-row relational database team. -/
inductive Table1Attr : Type where
  | surname
  | hometown
  | salary
  deriving DecidableEq

/-- Attribute values occurring in the six-row relational database team. -/
inductive Table1Val : Type where
  | balbuk
  | barambah
  | jones
  | smith
  | williams
  | yunipingu
  | watarru
  | amata
  | finke
  | sal70000
  | sal90000
  | sal100000
  deriving DecidableEq

/-- First row of the six-row database team (`Balbuk`, `Watarru`, `70,000`). -/
def table1Row1 : FirstOrder.Assignment Table1Attr Table1Val
  | .surname => .balbuk
  | .hometown => .watarru
  | .salary => .sal70000

/-- Second row of the six-row database team (`Barambah`, `Amata`, `90,000`). -/
def table1Row2 : FirstOrder.Assignment Table1Attr Table1Val
  | .surname => .barambah
  | .hometown => .amata
  | .salary => .sal90000

/-- Third row of the six-row database team (`Jones`, `Finke`, `100,000`). -/
def table1Row3 : FirstOrder.Assignment Table1Attr Table1Val
  | .surname => .jones
  | .hometown => .finke
  | .salary => .sal100000

/-- Fourth row of the six-row database team (`Smith`, `Watarru`, `70,000`). -/
def table1Row4 : FirstOrder.Assignment Table1Attr Table1Val
  | .surname => .smith
  | .hometown => .watarru
  | .salary => .sal70000

/-- Fifth row of the six-row database team (`Williams`, `Amata`, `90,000`). -/
def table1Row5 : FirstOrder.Assignment Table1Attr Table1Val
  | .surname => .williams
  | .hometown => .amata
  | .salary => .sal90000

/-- Sixth row of the six-row database team (`Yunipingu`, `Finke`, `100,000`). -/
def table1Row6 : FirstOrder.Assignment Table1Attr Table1Val
  | .surname => .yunipingu
  | .hometown => .finke
  | .salary => .sal100000

/-- The six-row database team over `Table1Attr` and `Table1Val`. -/
def table1Team : FirstOrder.Team Table1Attr Table1Val :=
  {table1Row1, table1Row2, table1Row3, table1Row4, table1Row5, table1Row6}

private lemma mem_table1Team_iff {s : FirstOrder.Assignment Table1Attr Table1Val} :
    s ∈ table1Team ↔
      s = table1Row1 ∨ s = table1Row2 ∨ s = table1Row3 ∨
        s = table1Row4 ∨ s = table1Row5 ∨ s = table1Row6 := by
  simp [table1Team]

private lemma table1_eq_of_surname {s s' : FirstOrder.Assignment Table1Attr Table1Val}
    (hs : s ∈ table1Team) (hs' : s' ∈ table1Team) (h : s .surname = s' .surname) :
    s = s' := by
  rw [mem_table1Team_iff] at hs hs'
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | cases h

/-- In `table1Team`, `hometown` and `salary` leave `surname` anonymous. -/
theorem table1_modelsAnon_hometown_salary_surname :
    table1Team.ModelsAnon [.hometown, .salary] [.surname] := by
  rw [modelsAnon_iff]
  intro s hs
  rw [mem_table1Team_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨table1Row4, by simp [table1Team], rfl, by decide⟩
  · exact ⟨table1Row5, by simp [table1Team], rfl, by decide⟩
  · exact ⟨table1Row6, by simp [table1Team], rfl, by decide⟩
  · exact ⟨table1Row1, by simp [table1Team], rfl, by decide⟩
  · exact ⟨table1Row2, by simp [table1Team], rfl, by decide⟩
  · exact ⟨table1Row3, by simp [table1Team], rfl, by decide⟩

/-- In `table1Team`, `surname` functionally determines `hometown` and `salary`. -/
theorem table1_modelsDep_surname :
    table1Team.ModelsDep [.surname] [.hometown, .salary] := by
  rw [modelsDep_iff]
  intro s hs s' hs' hxeq
  have hsur : s .surname = s' .surname := by
    simpa [FirstOrder.evalTuple_cons, FirstOrder.evalTuple_nil] using hxeq
  rw [table1_eq_of_surname hs hs' hsur]

/-- In `table1Team`, `surname` does not leave `hometown` and `salary` anonymous. -/
theorem table1_not_modelsAnon_surname :
    ¬ table1Team.ModelsAnon [.surname] [.hometown, .salary] :=
  fun han ↦ modelsAnon_not_modelsDep ⟨table1Row1, by simp [table1Team]⟩ han
    table1_modelsDep_surname

/-- First row `(0, 0, 0)` of the four-row Boolean team. -/
def table2Row0 : FirstOrder.Assignment (Fin 3) Bool := ![false, false, false]

/-- Second row `(0, 1, 0)` of the four-row Boolean team. -/
def table2Row1 : FirstOrder.Assignment (Fin 3) Bool := ![false, true, false]

/-- Third row `(1, 0, 1)` of the four-row Boolean team. -/
def table2Row2 : FirstOrder.Assignment (Fin 3) Bool := ![true, false, true]

/-- Fourth row `(1, 1, 1)` of the four-row Boolean team. -/
def table2Row3 : FirstOrder.Assignment (Fin 3) Bool := ![true, true, true]

/-- Four-row Boolean team `(0,0,0), (0,1,0), (1,0,1), (1,1,1)` demonstrating failure of
transitivity for anonymity atoms. -/
def table2Team : FirstOrder.Team (Fin 3) Bool :=
  {table2Row0, table2Row1, table2Row2, table2Row3}

private lemma mem_table2Team_iff {s : FirstOrder.Assignment (Fin 3) Bool} :
    s ∈ table2Team ↔
      s = table2Row0 ∨ s = table2Row1 ∨ s = table2Row2 ∨ s = table2Row3 := by
  simp [table2Team]

/-- The four-row Boolean team `table2Team` satisfies $x \mathbin{\Upsilon} y$. -/
theorem table2_modelsAnon_xy : table2Team.ModelsAnon [0] [1] := by
  rw [modelsAnon_iff]
  intro s hs
  rw [mem_table2Team_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨table2Row1, by simp [table2Team], rfl, by decide⟩
  · exact ⟨table2Row0, by simp [table2Team], rfl, by decide⟩
  · exact ⟨table2Row3, by simp [table2Team], rfl, by decide⟩
  · exact ⟨table2Row2, by simp [table2Team], rfl, by decide⟩

/-- The four-row Boolean team `table2Team` satisfies $y \mathbin{\Upsilon} z$. -/
theorem table2_modelsAnon_yz : table2Team.ModelsAnon [1] [2] := by
  rw [modelsAnon_iff]
  intro s hs
  rw [mem_table2Team_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨table2Row2, by simp [table2Team], rfl, by decide⟩
  · exact ⟨table2Row3, by simp [table2Team], rfl, by decide⟩
  · exact ⟨table2Row0, by simp [table2Team], rfl, by decide⟩
  · exact ⟨table2Row1, by simp [table2Team], rfl, by decide⟩

/-- Every assignment in `table2Team` has equal `0`-th and `2`-nd coordinates (`x = z`). -/
theorem table2_eq_xz : ∀ s ∈ table2Team, s 0 = s 2 := by
  intro s hs
  rw [mem_table2Team_iff] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> rfl

/-- The four-row Boolean team `table2Team` fails $x \mathbin{\Upsilon} z$. -/
theorem table2_not_modelsAnon_xz : ¬ table2Team.ModelsAnon [0] [2] := by
  rw [modelsAnon_iff]
  intro h
  rcases h table2Row0 (by simp [table2Team]) with ⟨s', hs', hxeq, hzne⟩
  have h0 : table2Row0 0 = s' 0 := by
    simpa [FirstOrder.evalTuple_cons, FirstOrder.evalTuple_nil] using hxeq
  have h2 : table2Row0 2 = s' 2 := by
    rw [← table2_eq_xz table2Row0 (by simp [table2Team]), h0, table2_eq_xz s' hs']
  apply hzne
  simp [FirstOrder.evalTuple_cons, FirstOrder.evalTuple_nil, h2]

/-- Anonymity atoms are not transitive: there exist a team `X` and tuples `x, y, z` such that
`X` satisfies $x \mathbin{\Upsilon} y$ and $y \mathbin{\Upsilon} z$, yet fails
$x \mathbin{\Upsilon} z$. -/
theorem exists_modelsAnon_not_trans :
    ∃ (X : FirstOrder.Team (Fin 3) Bool) (x y z : List (Fin 3)),
      X.ModelsAnon x y ∧ X.ModelsAnon y z ∧ ¬ X.ModelsAnon x z :=
  ⟨table2Team, [0], [1], [2],
    table2_modelsAnon_xy, table2_modelsAnon_yz, table2_not_modelsAnon_xz⟩

/-- Characterization of intuitionistic team implication `(pub = priv) → (data ϒ address)`: it
holds on `X` iff every subteam `Y ⊆ { s ∈ X | s pub = s priv }` satisfies `data ϒ address`. -/
theorem example1_imp_modelsAnon_iff {L : FirstOrder.Language.{w, u'}} {V : Type u} {M : Type v}
    [L.Structure M] (X : FirstOrder.Team V M) (pub priv : V) (data address : List V) :
    FirstOrder.Language.TeamFormula.TeamModels (L := L) X
      (.imp (.fo ((Term.var (L := L) pub).equal (Term.var (L := L) priv)))
        (.anon data address)) ↔
      ∀ Y : FirstOrder.Team V M,
        Y ⊆ { s ∈ X | s pub = s priv } → Y.ModelsAnon data address := by
  have hflat :
      (FirstOrder.Language.TeamFormula.fo
        ((Term.var (L := L) pub).equal (Term.var (L := L) priv)) : L.TeamFormula V).IsFlat :=
    trivial
  rw [FirstOrder.Language.TeamFormula.teamModels_imp_of_isFlat hflat X]
  have hsub :
      { s ∈ X | FirstOrder.Language.TeamFormula.TeamModels ({s} : FirstOrder.Team V M)
        (.fo ((Term.var (L := L) pub).equal (Term.var (L := L) priv))) } =
        { s ∈ X | s pub = s priv } := by
    ext s
    simp [FirstOrder.Language.TeamFormula.teamModels_fo, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.Term.equal]
  rw [hsub]
  simp only [FirstOrder.Language.TeamFormula.teamModels_anon]

/-- Intuitionistic implication `(pub = priv) → (data ϒ address)` holds on `X` iff the subteam
`{ s ∈ X | s pub = s priv }` is empty (because singleton teams never satisfy anonymity). -/
theorem example1_imp_modelsAnon_iff_empty {L : FirstOrder.Language.{w, u'}} {V : Type u}
    {M : Type v} [L.Structure M] (X : FirstOrder.Team V M) (pub priv : V)
    (data address : List V) :
    FirstOrder.Language.TeamFormula.TeamModels (L := L) X
      (.imp (.fo ((Term.var (L := L) pub).equal (Term.var (L := L) priv)))
        (.anon data address)) ↔
      { s ∈ X | s pub = s priv } = ∅ := by
  rw [example1_imp_modelsAnon_iff]
  constructor
  · intro h
    refine Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_
    rcases modelsAnon_iff.mp (h {s} (Set.singleton_subset_iff.mpr hs)) s rfl with
      ⟨s', hs', _, hyne⟩
    rw [Set.mem_singleton_iff] at hs'
    subst hs'
    exact hyne rfl
  · intro hemp Y hY
    rw [hemp, Set.subset_empty_iff] at hY
    subst hY
    exact modelsAnon_empty data address

/-- Intuitionistic implication `(pub = priv) → (data ϒ address)` implies that anonymity holds on
the subteam `{ s ∈ X | s pub = s priv }`. -/
theorem example1_imp_modelsAnon_subset {L : FirstOrder.Language.{w, u'}} {V : Type u}
    {M : Type v} [L.Structure M] {X : FirstOrder.Team V M} {pub priv : V}
    {data address : List V}
    (h : FirstOrder.Language.TeamFormula.TeamModels (L := L) X
      (.imp (.fo ((Term.var (L := L) pub).equal (Term.var (L := L) priv)))
        (.anon data address))) :
    FirstOrder.Team.ModelsAnon { s ∈ X | s pub = s priv } data address :=
  (example1_imp_modelsAnon_iff X pub priv data address).mp h _ Set.Subset.rfl

/-- Anonymity on `{ s ∈ X | s pub = s priv }` does not conversely imply intuitionistic team
implication `(pub = priv) → (data ϒ address)` when that subteam is nonempty. -/
theorem exists_subset_modelsAnon_not_imp :
    ∃ (inst : FirstOrder.Language.empty.Structure Bool)
      (X : FirstOrder.Team (Fin 4) Bool) (pub priv : Fin 4) (data address : List (Fin 4)),
      FirstOrder.Team.ModelsAnon { s ∈ X | s pub = s priv } data address ∧
        ¬ @FirstOrder.Language.TeamFormula.TeamModels FirstOrder.Language.empty (Fin 4) Bool
          inst X
          (.imp (.fo ((Term.var (L := FirstOrder.Language.empty) pub).equal
            (Term.var (L := FirstOrder.Language.empty) priv))) (.anon data address)) := by
  let inst : FirstOrder.Language.empty.Structure Bool :=
    ⟨fun f ↦ Empty.elim f, fun r ↦ Empty.elim r⟩
  let s₀ : FirstOrder.Assignment (Fin 4) Bool := ![false, false, false, false]
  let s₁ : FirstOrder.Assignment (Fin 4) Bool := ![false, false, false, true]
  let X : FirstOrder.Team (Fin 4) Bool := {s₀, s₁}
  have hsub : { s ∈ X | s 0 = s 1 } = X := by
    ext s
    simp only [X, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro (rfl | rfl) <;> rfl
  refine ⟨inst, X, 0, 1, [2], [3], ?_, ?_⟩
  · rw [hsub, modelsAnon_iff]
    intro s hs
    rcases hs with rfl | rfl
    · exact ⟨s₁, by simp [X], rfl, by decide⟩
    · exact ⟨s₀, by simp [X], rfl, by decide⟩
  · have hiff := @example1_imp_modelsAnon_iff_empty FirstOrder.Language.empty (Fin 4) Bool
      inst X 0 1 [2] [3]
    rw [hiff, hsub]
    exact fun hemp ↦ Set.eq_empty_iff_forall_notMem.mp hemp s₀ (Set.mem_insert s₀ {s₁})

/-- Under the tensor-split translation `(¬(pub = priv)) ⊗ (data ϒ address)` of implication in
first-order team logic, a team `X` satisfies the formula iff there exists a subteam `X₂ ⊆ X`
containing `{ s ∈ X | s pub = s priv }` that satisfies `data ϒ address`. -/
theorem example1_tensor_modelsAnon_iff {L : FirstOrder.Language.{w, u'}} {V : Type u}
    {M : Type v} [L.Structure M] (X : FirstOrder.Team V M) (pub priv : V)
    (data address : List V) :
    FirstOrder.Language.TeamFormula.TeamModels (L := L) X
      (.tensor (.fo (.not ((Term.var (L := L) pub).equal (Term.var (L := L) priv))))
        (.anon data address)) ↔
      ∃ X₂ : FirstOrder.Team V M,
        X₂ ⊆ X ∧ { s ∈ X | s pub = s priv } ⊆ X₂ ∧ X₂.ModelsAnon data address := by
  simp only [FirstOrder.Language.TeamFormula.teamModels_tensor,
    FirstOrder.Language.TeamFormula.teamModels_fo,
    FirstOrder.Language.TeamFormula.teamModels_anon]
  constructor
  · rintro ⟨X₁, X₂, hU, h₁, h₂⟩
    refine ⟨X₂, fun s hs ↦ hU ▸ Set.mem_union_right X₁ hs, fun s ⟨hsX, hspub⟩ ↦ ?_, h₂⟩
    rw [← hU] at hsX
    rcases hsX with hs₁ | hs₂
    · have hne : s pub ≠ s priv := by
        simpa [FirstOrder.Language.Formula.Realize, FirstOrder.Language.Term.equal] using
          h₁ s hs₁
      exact False.elim (hne hspub)
    · exact hs₂
  · rintro ⟨X₂, hX₂X, hsub, h₂⟩
    refine ⟨X \ X₂, X₂, Set.sdiff_union_of_subset hX₂X, fun s ⟨hsX, hsX₂⟩ ↦ ?_, h₂⟩
    simp only [FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_not, FirstOrder.Language.Term.equal,
      FirstOrder.Language.BoundedFormula.realize_bdEqual, FirstOrder.Language.Term.realize_relabel,
      Function.comp_apply, Sum.elim_inl, FirstOrder.Language.Term.realize_var]
    exact fun hspub ↦ hsX₂ (hsub ⟨hsX, hspub⟩)

/-- Characterization of lax existential attribute update `∃ x (φ ∧ (data ++ [x]) ϒ address)`: it
holds on `X` iff there is a nonempty-valued choice map `F : Assignment V M → Set M` whose updated
team `{ t | ∃ s ∈ X, ∃ a ∈ F s, t = Function.update s x a }` satisfies `φ` and
`(data ++ [x]) ϒ address`. -/
theorem example2_ex_and_modelsAnon_iff {L : FirstOrder.Language.{w, u'}} {V : Type u}
    {M : Type v} [DecidableEq V] [L.Structure M]
    (X : FirstOrder.Team V M) (x : V) (φ : L.Formula V) (data address : List V) :
    FirstOrder.Language.TeamFormula.TeamModels X
      (.ex x (.and (.fo φ) (.anon (data ++ [x]) address))) ↔
      ∃ F : FirstOrder.Assignment V M → Set M,
        (∀ s ∈ X, (F s).Nonempty) ∧
        (∀ t ∈ ({ t : FirstOrder.Assignment V M |
          ∃ s ∈ X, ∃ a ∈ F s, t = Function.update s x a } : FirstOrder.Team V M),
          φ.Realize t) ∧
        FirstOrder.Team.ModelsAnon
          ({ t : FirstOrder.Assignment V M |
            ∃ s ∈ X, ∃ a ∈ F s, t = Function.update s x a } : FirstOrder.Team V M)
          (data ++ [x]) address := by
  rw [FirstOrder.Language.TeamFormula.teamModels_ex]
  refine exists_congr fun F ↦ and_congr_right fun _ ↦ ?_
  have hset :
      ({ t : FirstOrder.Assignment V M |
          ∃ s ∈ X, ∃ a ∈ F s, t x = a ∧ ∀ w, w ≠ x → t w = s w } : FirstOrder.Team V M) =
        { t : FirstOrder.Assignment V M |
          ∃ s ∈ X, ∃ a ∈ F s, t = Function.update s x a } := by
    ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, a, ha, htx, htw⟩
      refine ⟨s, hs, a, ha, funext fun w ↦ ?_⟩
      by_cases hwx : w = x
      · subst hwx; simpa using htx
      · rw [htw w hwx, Function.update_of_ne hwx]
    · rintro ⟨s, hs, a, ha, rfl⟩
      exact ⟨s, hs, a, ha, Function.update_self x a s,
        fun w hw ↦ Function.update_of_ne hw a s⟩
  rw [hset, FirstOrder.Language.TeamFormula.teamModels_and,
    FirstOrder.Language.TeamFormula.teamModels_fo,
    FirstOrder.Language.TeamFormula.teamModels_anon]

end TablesAndExamples

/-! ### $k$-Anonymity Atoms -/

section KAnonAtoms

variable {V : Type u} {M : Type v}

/-- A $k$-anonymity atom $x \mathbin{\Upsilon}_k y$ represented as a triple `(x, k, y)`. -/
abbrev KAnonAtom (V : Type u) : Type u := List V × ℕ × List V

/-- A $k$-anonymity atom $x \mathbin{\Upsilon}_k y$ is *simple* if `y` has length `1`
(`|y| = 1`). -/
def KAnonAtom.IsSimple (a : KAnonAtom V) : Prop :=
  a.2.2.length = 1

@[simp, grind =]
lemma kAnonAtom_isSimple_iff (a : KAnonAtom V) :
    KAnonAtom.IsSimple a ↔ a.2.2.length = 1 :=
  Iff.rfl

/-- Team satisfaction $X \models x \mathbin{\Upsilon}_k y$ of a $k$-anonymity atom
`a = (x, k, y)`. -/
def Team.ModelsKAnonAtom (X : FirstOrder.Team V M) (a : KAnonAtom V) : Prop :=
  X.ModelsKAnon a.2.1 a.1 a.2.2

@[simp, grind =]
lemma team_modelsKAnonAtom_iff (X : FirstOrder.Team V M) (a : KAnonAtom V) :
    Team.ModelsKAnonAtom X a ↔ X.ModelsKAnon a.2.1 a.1 a.2.2 :=
  Iff.rfl

/-- Finite-set $k$-anonymity atom $x \mathbin{\Upsilon}_k y$ over finite variable sets. -/
abbrev SetKAnonAtom (V : Type u) : Type u := Finset V × ℕ × Finset V

/-- A finite-set $k$-anonymity atom $x \mathbin{\Upsilon}_k y$ is *simple* if `|y| = 1`. -/
def SetKAnonAtom.IsSimple (a : SetKAnonAtom V) : Prop :=
  a.2.2.card = 1

@[simp, grind =]
lemma setKAnonAtom_isSimple_iff (a : SetKAnonAtom V) :
    SetKAnonAtom.IsSimple a ↔ a.2.2.card = 1 :=
  Iff.rfl

/-- Team satisfaction of a finite-set $k$-anonymity atom `a = (x, k, y)`. -/
def Team.ModelsSetKAnonAtom (X : FirstOrder.Team V M) (a : SetKAnonAtom V) : Prop :=
  X.ModelsKAnonSet a.2.1 a.1 a.2.2

@[simp, grind =]
lemma team_modelsSetKAnonAtom_iff (X : FirstOrder.Team V M) (a : SetKAnonAtom V) :
    Team.ModelsSetKAnonAtom X a ↔ X.ModelsKAnonSet a.2.1 a.1 a.2.2 :=
  Iff.rfl

/-- Every team satisfies $1$-anonymity $x \mathbin{\Upsilon}_1 y$. -/
theorem modelsKAnon_one (X : FirstOrder.Team V M) (x y : List V) :
    X.ModelsKAnon 1 x y :=
  FirstOrder.Team.modelsKAnon_one X x y

/-- $2$-anonymity $x \mathbin{\Upsilon}_2 y$ is equivalent to the anonymity atom
$x \mathbin{\Upsilon} y$. -/
theorem modelsKAnon_two_iff_modelsAnon (X : FirstOrder.Team V M) (x y : List V) :
    X.ModelsKAnon 2 x y ↔ X.ModelsAnon x y :=
  FirstOrder.Team.modelsKAnon_two_iff_modelsAnon X x y

/-- $2$-anonymity `X.ModelsKAnon 2 [0] [1]` differs from requiring at least `2` assignments
`s' ∈ X` matching `s` on `[0]` and differing from `s` on `[1]`. -/
theorem exists_modelsKAnon_ne_other_fiber_count :
    ∃ X : FirstOrder.Team (Fin 2) Bool,
      X.ModelsKAnon 2 [0] [1] ∧
        ¬ (∀ s ∈ X, (2 : ℕ∞) ≤
          { s' ∈ X | evalTuple s [0] = evalTuple s' [0] ∧
            evalTuple s [1] ≠ evalTuple s' [1] }.encard) := by
  let s₀ : FirstOrder.Assignment (Fin 2) Bool := ![false, false]
  let s₁ : FirstOrder.Assignment (Fin 2) Bool := ![false, true]
  let X : FirstOrder.Team (Fin 2) Bool := {s₀, s₁}
  refine ⟨X, ?_, ?_⟩
  · rw [modelsKAnon_two_iff_modelsAnon, modelsAnon_iff]
    intro s hs
    rcases hs with rfl | rfl
    · exact ⟨s₁, by simp [X], rfl, by decide⟩
    · exact ⟨s₀, by simp [X], rfl, by decide⟩
  · intro h
    have h0 := h s₀ (by simp [X])
    have hset :
        { s' ∈ X | evalTuple s₀ [0] = evalTuple s' [0] ∧
          evalTuple s₀ [1] ≠ evalTuple s' [1] } = {s₁} := by
      ext s'
      simp only [X, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, _, hne⟩
        · exact False.elim (hne rfl)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, rfl, by decide⟩
    rw [hset, Set.encard_singleton] at h0
    exact absurd h0 (by decide)

/-- Counterexample at `k = 2` on `X = {s₀, s₁}` (`s₀ = (0,0), s₁ = (1,1)`) showing that placing
`s(x) = s'(i)(x)` inside the `i < j` conjunction is strictly weaker than $k$-anonymity. -/
theorem exists_literal_chain_not_modelsKAnon :
    ∃ (X : FirstOrder.Team (Fin 2) Bool) (x y : List (Fin 2)),
      (∀ s ∈ X, ∃ s' : Fin 2 → FirstOrder.Assignment (Fin 2) Bool,
        (∀ i, s' i ∈ X) ∧
        ∀ i j : Fin 2, i < j →
          (evalTuple s x = evalTuple (s' i) x ∧
           evalTuple (s' i) y ≠ evalTuple (s' j) y)) ∧
      ¬ X.ModelsKAnon 2 x y := by
  let s₀ : FirstOrder.Assignment (Fin 2) Bool := ![false, false]
  let s₁ : FirstOrder.Assignment (Fin 2) Bool := ![true, true]
  let X : FirstOrder.Team (Fin 2) Bool := {s₀, s₁}
  refine ⟨X, [0], [1], ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | rfl
    · refine ⟨fun i ↦ if i = 0 then s₀ else s₁, ?_, ?_⟩
      · rw [Fin.forall_fin_two]
        exact ⟨by simp [X], by simp [X]⟩
      · rw [Fin.forall_fin_two]
        simp only [Fin.forall_fin_two, Fin.isValue, lt_irrefl, IsEmpty.forall_iff,
          Fin.zero_lt_one, forall_true_left, ↓reduceIte, one_ne_zero, and_true, true_and]
        decide
    · refine ⟨fun i ↦ if i = 0 then s₁ else s₀, ?_, ?_⟩
      · rw [Fin.forall_fin_two]
        exact ⟨by simp [X], by simp [X]⟩
      · rw [Fin.forall_fin_two]
        simp only [Fin.forall_fin_two, Fin.isValue, lt_irrefl, IsEmpty.forall_iff,
          Fin.zero_lt_one, forall_true_left, ↓reduceIte, one_ne_zero, and_true, true_and]
        decide
  · rw [modelsKAnon_two_iff_modelsAnon, modelsAnon_iff]
    intro h
    rcases h s₀ (by simp [X]) with ⟨s', hs', hxeq, hyne⟩
    rcases hs' with rfl | rfl
    · exact hyne rfl
    · exact absurd hxeq (by decide)

/-- Repaired $k$-tuple existential characterization of $k$-anonymity: `X.ModelsKAnon k x y` holds
for all `k : ℕ` iff every `s ∈ X` admits `k` assignments `s' : Fin k → Assignment V M` in `X`
matching `s` on `x` (`∀ i, evalTuple s x = evalTuple (s' i) x`) with pairwise distinct `y`-tuples
(`∀ i j : Fin k, i < j → evalTuple (s' i) y ≠ evalTuple (s' j) y`). -/
theorem modelsKAnon_iff_exists_tuple (X : FirstOrder.Team V M) (k : ℕ) (x y : List V) :
    X.ModelsKAnon k x y ↔
      ∀ s ∈ X, ∃ s' : Fin k → FirstOrder.Assignment V M,
        (∀ i, s' i ∈ X) ∧
        (∀ i, evalTuple s x = evalTuple (s' i) x) ∧
        (∀ i j : Fin k, i < j → evalTuple (s' i) y ≠ evalTuple (s' j) y) := by
  rw [FirstOrder.Team.modelsKAnon_iff_exists_fin_injective]
  refine forall₂_congr fun s _ ↦ exists_congr fun s' ↦ and_congr_right fun _ ↦ ?_
  refine and_congr ⟨fun h i ↦ (h i).symm, fun h i ↦ (h i).symm⟩ ⟨?_, ?_⟩
  · intro hinj i j hij heq
    exact (ne_of_lt hij) (hinj heq)
  · intro hpair i j heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact False.elim (hpair i j hlt heq)
    · rfl
    · exact False.elim (hpair j i hgt heq.symm)

end KAnonAtoms

end Papers.arxiv_2210_07834
