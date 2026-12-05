module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jens Kötters, Stefan E. Schmidt, "Orbital
   Semilattices", arXiv:2206.07790 (v1), https://arxiv.org/abs/2206.07790v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Defs.Lattice
public import Papers.arxiv_2206_07790.Defs
public import Papers.arxiv_2206_07790.PartialTrans

/-!
# Table Algebra as an Orbital Semilattice

Formalization of Section 3.2 ("Example: Table Algebra") of Jens Kötters and Stefan E. Schmidt,
*Orbital Semilattices* (`arXiv:2206.07790v1`), under standard Lean axioms.

A table over a set `G` is a set of named tuples sharing a common finite domain of definition.
Equipped with the natural join `Table.natJoin` as meet, the empty table `Table.empty` as bottom,
the unit table `Table.unit` as top, right multiplication `Table.rmul` by finite partial
transformations, diagonal tables `Table.diag`, and the schema map `Table.schema`, the collection
`Table G` forms an orbital semilattice whenever `G` is nonempty.

## Main declarations

* `Table`: uniform sets of named tuples over `G`, with `Membership`, `Table.schema`,
  `Table.empty`, and `Table.unit`.
* `Table.natJoin`, `Table.instSemilatticeInf`, `Table.instBoundedOrder`: natural join and bounded
  meet-semilattice structure on `Table G`.
* `Table.le_iff_restrict_subset`, `Table.le_iff_forall_restrict_mem`: order characterization by
  restriction to the target schema.
* `Table.rmul`, `Table.diag`: right multiplication by finite partial transformations and diagonal
  tables.
* `Table.instOrbitalSemilattice`: proof that `Table G` is an orbital semilattice for
  `[Nonempty G]`.
* `table_bool_nontrivial_diag`: non-vacuity sanity check in `Table Bool`.

## Source correspondence

* `arxiv.tex` Section 3.2: `Table`, `Table.schema`, `Table.empty`,
  `Table.unit`.
* `arxiv.tex` Section 3.2 (Definition `\label{natjoin0}`): `Table.natJoin`,
  `Table.instSemilatticeInf`, `Table.instBoundedOrder`.
* `arxiv.tex` Section 3.2 (Proposition `\label{order0}`): `Table.le_iff_restrict_subset`,
  `Table.le_iff_forall_restrict_mem`.
* `arxiv.tex` Section 3.2: `Table.rmul`, `Table.diag`.
* `arxiv.tex` Section 3.2 (Theorem `\label{orbital0}`): `Table.instOrbitalSemilattice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

/-- A table over `G`: a set of named tuples with a uniform finite domain of definition. -/
@[ext]
structure Table (G : Type*) where
  /-- The underlying set of named tuples belonging to the table. -/
  tuples : Set (NamedTuple G)
  /-- All tuples in the table share the same domain of definition. -/
  uniform : ∀ t₁ ∈ tuples, ∀ t₂ ∈ tuples, t₁.dom = t₂.dom

namespace Table

variable {G : Type*}

/-! ### Membership, empty and unit tables, and schema -/

instance instMembership : Membership (NamedTuple G) (Table G) :=
  ⟨fun T t ↦ t ∈ T.tuples⟩

@[simp]
theorem mem_tuples {T : Table G} {t : NamedTuple G} : t ∈ T.tuples ↔ t ∈ T :=
  Iff.rfl

theorem ext_mem {T₁ T₂ : Table G} (h : ∀ t, t ∈ T₁ ↔ t ∈ T₂) : T₁ = T₂ :=
  Table.ext (Set.ext h)

theorem uniform_mem {T : Table G} {t₁ t₂ : NamedTuple G} (h₁ : t₁ ∈ T) (h₂ : t₂ ∈ T) :
    t₁.dom = t₂.dom :=
  T.uniform t₁ h₁ t₂ h₂

/-- The empty table $\emptyset$. -/
def empty : Table G where
  tuples := ∅
  uniform := fun _ h ↦ h.elim

@[simp]
theorem notMem_empty (t : NamedTuple G) : t ∉ (empty : Table G) :=
  id

theorem eq_empty_iff {T : Table G} : T = empty ↔ ∀ t, t ∉ T := by
  constructor
  · rintro rfl t
    exact notMem_empty t
  · intro h
    exact ext_mem fun t ↦ ⟨fun ht ↦ (h t ht).elim, fun ht ↦ (notMem_empty t ht).elim⟩

theorem ne_empty_iff_nonempty {T : Table G} : T ≠ empty ↔ T.tuples.Nonempty := by
  rw [ne_eq, eq_empty_iff]
  push Not
  rfl

/-- The unit table $\{\langle\rangle\}$ containing only the empty named tuple. -/
def unit : Table G where
  tuples := {NamedTuple.empty}
  uniform := by
    rintro _ rfl _ rfl
    rfl

@[simp]
theorem mem_unit_iff {t : NamedTuple G} : t ∈ (unit : Table G) ↔ t = NamedTuple.empty :=
  Iff.rfl

theorem unit_ne_empty : (unit : Table G) ≠ empty := by
  rw [ne_empty_iff_nonempty]
  exact ⟨NamedTuple.empty, mem_unit_iff.2 rfl⟩

/-- The schema of a table: the common domain of its tuples when nonempty, and `Set.univ` for the
empty table. -/
noncomputable def schema (T : Table G) : Set ℕ := by
  classical
  exact if h : T.tuples.Nonempty then h.choose.dom else Set.univ

theorem schema_eq_dom_of_mem {T : Table G} {t : NamedTuple G} (ht : t ∈ T) :
    T.schema = t.dom := by
  classical
  have hne : T.tuples.Nonempty := ⟨t, ht⟩
  simp only [schema, hne, ↓reduceDIte]
  exact T.uniform hne.choose hne.choose_spec t ht

@[simp]
theorem schema_empty : (empty : Table G).schema = Set.univ := by
  classical
  have hne : ¬ (empty : Table G).tuples.Nonempty := by
    rintro ⟨t, ht⟩
    exact notMem_empty t ht
  simp only [schema, hne, ↓reduceDIte]

@[simp]
theorem schema_unit : (unit : Table G).schema = ∅ := by
  rw [schema_eq_dom_of_mem (t := NamedTuple.empty) (mem_unit_iff.2 rfl), NamedTuple.dom_empty]

theorem schema_finite_of_nonempty {T : Table G} (h : T.tuples.Nonempty) : T.schema.Finite := by
  obtain ⟨t, ht⟩ := h
  rw [schema_eq_dom_of_mem ht, NamedTuple.dom_def]
  exact t.dom_finite

theorem schema_eq_univ_iff {T : Table G} : T.schema = Set.univ ↔ T = empty := by
  constructor
  · intro huniv
    by_contra hne
    have hfin : T.schema.Finite := schema_finite_of_nonempty (ne_empty_iff_nonempty.1 hne)
    rw [huniv] at hfin
    exact Set.infinite_univ hfin
  · rintro rfl
    exact schema_empty

/-! ### Natural join and bounded meet-semilattice structure -/

private theorem restrict_empty (t : NamedTuple G) : t.restrict ∅ = NamedTuple.empty := by
  rw [NamedTuple.eq_empty_iff_dom_empty, NamedTuple.dom_restrict, Set.inter_empty]

/-- The natural join $T_1 \Join T_2$ of two tables. -/
def natJoin (T₁ T₂ : Table G) : Table G where
  tuples :=
    {t : NamedTuple G |
      t.dom = T₁.schema ∪ T₂.schema ∧ t.restrict T₁.schema ∈ T₁ ∧ t.restrict T₂.schema ∈ T₂}
  uniform := by
    rintro t₁ ⟨h₁, _, _⟩ t₂ ⟨h₂, _, _⟩
    exact h₁.trans h₂.symm

@[simp]
theorem mem_natJoin_iff {T₁ T₂ : Table G} {t : NamedTuple G} :
    t ∈ T₁.natJoin T₂ ↔
      t.dom = T₁.schema ∪ T₂.schema ∧ t.restrict T₁.schema ∈ T₁ ∧ t.restrict T₂.schema ∈ T₂ :=
  Iff.rfl

theorem schema_natJoin_of_nonempty {T₁ T₂ : Table G} (h : (T₁.natJoin T₂).tuples.Nonempty) :
    (T₁.natJoin T₂).schema = T₁.schema ∪ T₂.schema := by
  obtain ⟨t, ht⟩ := h
  rw [schema_eq_dom_of_mem ht]
  exact (mem_natJoin_iff.1 ht).1

theorem natJoin_comm (T₁ T₂ : Table G) : T₁.natJoin T₂ = T₂.natJoin T₁ := by
  apply ext_mem
  intro t
  simp only [mem_natJoin_iff, Set.union_comm]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₃, h₂⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₃, h₂⟩⟩

private theorem natJoin_assoc_subset (T₁ T₂ T₃ : Table G) :
    ((T₁.natJoin T₂).natJoin T₃).tuples ⊆ (T₁.natJoin (T₂.natJoin T₃)).tuples := by
  intro t ht
  rw [mem_tuples, mem_natJoin_iff] at ht
  obtain ⟨htdom, ht₁₂, ht₃⟩ := ht
  have hne₁₂ : (T₁.natJoin T₂).tuples.Nonempty := ⟨t.restrict (T₁.natJoin T₂).schema, ht₁₂⟩
  have hsch₁₂ : (T₁.natJoin T₂).schema = T₁.schema ∪ T₂.schema :=
    schema_natJoin_of_nonempty hne₁₂
  rw [hsch₁₂] at htdom ht₁₂
  rw [mem_natJoin_iff] at ht₁₂
  obtain ⟨_, ht₁, ht₂⟩ := ht₁₂
  rw [NamedTuple.restrict_restrict, Set.union_inter_cancel_left] at ht₁
  rw [NamedTuple.restrict_restrict, Set.union_inter_cancel_right] at ht₂
  have ht₂₃ : t.restrict (T₂.schema ∪ T₃.schema) ∈ T₂.natJoin T₃ := by
    rw [mem_natJoin_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [NamedTuple.dom_restrict, htdom, Set.union_assoc, Set.union_inter_cancel_right]
    · rwa [NamedTuple.restrict_restrict, Set.union_inter_cancel_left]
    · rwa [NamedTuple.restrict_restrict, Set.union_inter_cancel_right]
  have hsch₂₃ : (T₂.natJoin T₃).schema = T₂.schema ∪ T₃.schema :=
    schema_natJoin_of_nonempty ⟨t.restrict (T₂.schema ∪ T₃.schema), ht₂₃⟩
  rw [mem_tuples, mem_natJoin_iff, hsch₂₃]
  exact ⟨by rw [htdom, Set.union_assoc], ht₁, ht₂₃⟩

theorem natJoin_assoc (T₁ T₂ T₃ : Table G) :
    (T₁.natJoin T₂).natJoin T₃ = T₁.natJoin (T₂.natJoin T₃) := by
  apply Table.ext
  apply Set.Subset.antisymm (natJoin_assoc_subset T₁ T₂ T₃)
  intro t ht
  rw [natJoin_comm T₁ (T₂.natJoin T₃), natJoin_comm T₂ T₃] at ht
  have h := natJoin_assoc_subset T₃ T₂ T₁ ht
  rwa [natJoin_comm T₂ T₁, natJoin_comm T₃ (T₁.natJoin T₂)] at h

@[simp]
theorem natJoin_idem (T : Table G) : T.natJoin T = T := by
  apply ext_mem
  intro t
  rw [mem_natJoin_iff, Set.union_self, and_self]
  constructor
  · rintro ⟨hdom, hres⟩
    rwa [← hdom, NamedTuple.restrict_dom] at hres
  · intro ht
    have hdom : t.dom = T.schema := (schema_eq_dom_of_mem ht).symm
    exact ⟨hdom, by rwa [← hdom, NamedTuple.restrict_dom]⟩

@[simp]
theorem empty_natJoin (T : Table G) : empty.natJoin T = empty := by
  rw [eq_empty_iff]
  intro t ht
  exact notMem_empty _ (mem_natJoin_iff.1 ht).2.1

@[simp]
theorem natJoin_empty (T : Table G) : T.natJoin empty = empty := by
  rw [natJoin_comm, empty_natJoin]

@[simp]
theorem unit_natJoin (T : Table G) : unit.natJoin T = T := by
  apply ext_mem
  intro t
  rw [mem_natJoin_iff, schema_unit, Set.empty_union, restrict_empty, mem_unit_iff]
  constructor
  · rintro ⟨hdom, _, hres⟩
    rwa [← hdom, NamedTuple.restrict_dom] at hres
  · intro ht
    have hdom : t.dom = T.schema := (schema_eq_dom_of_mem ht).symm
    exact ⟨hdom, rfl, by rwa [← hdom, NamedTuple.restrict_dom]⟩

@[simp]
theorem natJoin_unit (T : Table G) : T.natJoin unit = T := by
  rw [natJoin_comm, unit_natJoin]

instance instSemilatticeInf : SemilatticeInf (Table G) where
  le T₁ T₂ := T₁.natJoin T₂ = T₁
  le_refl := natJoin_idem
  le_trans T₁ T₂ T₃ h₁₂ h₂₃ := by
    calc
      T₁.natJoin T₃ = (T₁.natJoin T₂).natJoin T₃ := by rw [h₁₂]
      _ = T₁.natJoin (T₂.natJoin T₃) := natJoin_assoc T₁ T₂ T₃
      _ = T₁.natJoin T₂ := by rw [h₂₃]
      _ = T₁ := h₁₂
  le_antisymm T₁ T₂ h₁₂ h₂₁ := by
    calc
      T₁ = T₁.natJoin T₂ := h₁₂.symm
      _ = T₂.natJoin T₁ := natJoin_comm T₁ T₂
      _ = T₂ := h₂₁
  inf := natJoin
  inf_le_left T₁ T₂ := by
    calc
      (T₁.natJoin T₂).natJoin T₁ = T₁.natJoin (T₂.natJoin T₁) := natJoin_assoc T₁ T₂ T₁
      _ = T₁.natJoin (T₁.natJoin T₂) := by rw [natJoin_comm T₂ T₁]
      _ = (T₁.natJoin T₁).natJoin T₂ := (natJoin_assoc T₁ T₁ T₂).symm
      _ = T₁.natJoin T₂ := by rw [natJoin_idem]
  inf_le_right T₁ T₂ := by
    rw [natJoin_assoc, natJoin_idem]
  le_inf T₁ T₂ T₃ h₁₂ h₁₃ := by
    rw [← natJoin_assoc, h₁₂, h₁₃]

instance instBoundedOrder : BoundedOrder (Table G) where
  bot := empty
  bot_le := empty_natJoin
  top := unit
  le_top := natJoin_unit

theorem bot_def : (⊥ : Table G) = empty := rfl

theorem top_def : (⊤ : Table G) = unit := rfl

theorem inf_def (T₁ T₂ : Table G) : T₁ ⊓ T₂ = T₁.natJoin T₂ := rfl

theorem le_def (T₁ T₂ : Table G) : T₁ ≤ T₂ ↔ T₁.natJoin T₂ = T₁ := Iff.rfl

@[simp]
theorem mem_bot (t : NamedTuple G) : t ∉ (⊥ : Table G) :=
  notMem_empty t

@[simp]
theorem mem_top {t : NamedTuple G} : t ∈ (⊤ : Table G) ↔ t = NamedTuple.empty :=
  mem_unit_iff

@[simp]
theorem schema_bot : (⊥ : Table G).schema = Set.univ :=
  schema_empty

@[simp]
theorem schema_top : (⊤ : Table G).schema = ∅ :=
  schema_unit

@[simp]
theorem mem_inf_iff {T₁ T₂ : Table G} {t : NamedTuple G} :
    t ∈ T₁ ⊓ T₂ ↔
      t.dom = T₁.schema ∪ T₂.schema ∧ t.restrict T₁.schema ∈ T₁ ∧ t.restrict T₂.schema ∈ T₂ :=
  mem_natJoin_iff

/-! ### Order characterization -/

/-- Pointwise characterization of the table order: $T_1 \leq T_2$ iff restricting every tuple of
$T_1$ to the schema of $T_2$ yields a tuple in $T_2$. -/
theorem le_iff_forall_restrict_mem (T₁ T₂ : Table G) :
    T₁ ≤ T₂ ↔ ∀ t ∈ T₁, t.restrict T₂.schema ∈ T₂ := by
  constructor
  · intro h t ht
    rw [le_def] at h
    rw [← h, mem_natJoin_iff] at ht
    exact ht.2.2
  · intro h
    rw [le_def]
    by_cases hne : T₁.tuples.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      have hsub : T₂.schema ⊆ T₁.schema := by
        have hdom₂ : T₂.schema = (t₀.restrict T₂.schema).dom :=
          schema_eq_dom_of_mem (h t₀ ht₀)
        rw [hdom₂, NamedTuple.dom_restrict, ← schema_eq_dom_of_mem ht₀]
        exact Set.inter_subset_left
      have hunion : T₁.schema ∪ T₂.schema = T₁.schema := Set.union_eq_left.2 hsub
      apply ext_mem
      intro t
      rw [mem_natJoin_iff, hunion]
      constructor
      · rintro ⟨hdom, ht₁, _⟩
        rwa [← hdom, NamedTuple.restrict_dom] at ht₁
      · intro ht
        have hdom : t.dom = T₁.schema := (schema_eq_dom_of_mem ht).symm
        exact ⟨hdom, by rwa [← hdom, NamedTuple.restrict_dom], h t ht⟩
    · have hempty : T₁ = empty := by
        rw [eq_empty_iff]
        intro t ht
        exact hne ⟨t, ht⟩
      rw [hempty, empty_natJoin]

/-- Set-image characterization of the table order:
$T_1 \leq T_2 \iff \{t|_{\mathrm{schema}(T_2)} \mid t \in T_1\} \subseteq T_2$. -/
theorem le_iff_restrict_subset (T₁ T₂ : Table G) :
    T₁ ≤ T₂ ↔ (fun t ↦ t.restrict T₂.schema) '' T₁.tuples ⊆ T₂.tuples := by
  rw [le_iff_forall_restrict_mem]
  constructor
  · rintro h _ ⟨t, ht, rfl⟩
    exact h t ht
  · intro h t ht
    exact h ⟨t, ht, rfl⟩

theorem schema_subset_of_le {T₁ T₂ : Table G} (h : T₁ ≤ T₂) : T₂.schema ⊆ T₁.schema := by
  by_cases hne : T₁.tuples.Nonempty
  · obtain ⟨t, ht⟩ := hne
    have ht₂ : t.restrict T₂.schema ∈ T₂ := (le_iff_forall_restrict_mem T₁ T₂).1 h t ht
    rw [schema_eq_dom_of_mem ht₂, NamedTuple.dom_restrict, ← schema_eq_dom_of_mem ht]
    exact Set.inter_subset_left
  · have hempty : T₁ = empty := by
      rw [eq_empty_iff]
      intro t ht
      exact hne ⟨t, ht⟩
    rw [hempty, schema_empty]
    exact Set.subset_univ _

theorem le_of_tuples_subset {T₁ T₂ : Table G} (h : T₁.tuples ⊆ T₂.tuples) : T₁ ≤ T₂ := by
  rw [le_iff_forall_restrict_mem]
  intro t ht
  have ht₂ : t ∈ T₂ := h ht
  rw [schema_eq_dom_of_mem ht₂, NamedTuple.restrict_dom]
  exact ht₂

/-! ### Right multiplication and diagonal tables -/

/-- Right multiplication $T \cdot f := \{t \circ f \mid t \in T\}$ of a table by a finite partial
transformation. -/
def rmul (T : Table G) (f : NamedTuple ℕ) : Table G where
  tuples := {s | ∃ t ∈ T, s = t.comp f}
  uniform := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    rw [NamedTuple.dom_comp, NamedTuple.dom_comp, T.uniform t₁ ht₁ t₂ ht₂]

@[simp]
theorem mem_rmul_iff {T : Table G} {f : NamedTuple ℕ} {s : NamedTuple G} :
    s ∈ T.rmul f ↔ ∃ t ∈ T, s = t.comp f :=
  Iff.rfl

@[simp]
theorem empty_rmul (f : NamedTuple ℕ) : (empty : Table G).rmul f = empty := by
  rw [eq_empty_iff]
  rintro _ ⟨t, ht, _⟩
  exact notMem_empty t ht

@[simp]
theorem bot_rmul (f : NamedTuple ℕ) : (⊥ : Table G).rmul f = ⊥ :=
  empty_rmul f

theorem rmul_comp (T : Table G) (f g : NamedTuple ℕ) :
    (T.rmul f).rmul g = T.rmul (f.comp g) := by
  apply ext_mem
  intro s
  simp only [mem_rmul_iff]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, NamedTuple.comp_assoc t f g⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t.comp f, ⟨t, ht, rfl⟩, (NamedTuple.comp_assoc t f g).symm⟩

theorem schema_rmul_of_ne_bot {T : Table G} (hT : T ≠ ⊥) (f : NamedTuple ℕ) :
    (T.rmul f).schema = f.preimage T.schema := by
  obtain ⟨t, ht⟩ := ne_empty_iff_nonempty.1 hT
  have hmem : t.comp f ∈ T.rmul f := ⟨t, ht, rfl⟩
  rw [schema_eq_dom_of_mem hmem, NamedTuple.dom_comp, schema_eq_dom_of_mem ht]

/-- Diagonal table $E_{xy} := \{t \in G^{\{x, y\}} \mid t(x) = t(y)\}$. -/
def diag (G : Type*) (x y : ℕ) : Table G where
  tuples := {t : NamedTuple G | t.dom = {x, y} ∧ t.toPFun x = t.toPFun y}
  uniform := by
    rintro t₁ ⟨h₁, _⟩ t₂ ⟨h₂, _⟩
    exact h₁.trans h₂.symm

@[simp]
theorem mem_diag_iff {x y : ℕ} {t : NamedTuple G} :
    t ∈ diag G x y ↔ t.dom = {x, y} ∧ t.toPFun x = t.toPFun y :=
  Iff.rfl

theorem mem_diag_self_iff {x : ℕ} {t : NamedTuple G} :
    t ∈ diag G x x ↔ t.dom = {x} := by
  simp

theorem diag_ne_bot [Nonempty G] (x y : ℕ) : diag G x y ≠ ⊥ := by
  obtain ⟨g⟩ := ‹Nonempty G›
  rw [bot_def, ne_empty_iff_nonempty]
  refine ⟨NamedTuple.ofFinset {x, y} (fun _ ↦ g), ?_⟩
  rw [mem_tuples, mem_diag_iff]
  refine ⟨?_, ?_⟩
  · rw [NamedTuple.dom_ofFinset, Finset.coe_insert, Finset.coe_singleton]
  · apply Part.ext
    intro a
    simp

theorem diag_self_ne_bot [Nonempty G] (x : ℕ) : diag G x x ≠ ⊥ :=
  diag_ne_bot x x

@[simp]
theorem schema_diag [Nonempty G] (x y : ℕ) : (diag G x y).schema = {x, y} := by
  obtain ⟨t, ht⟩ := ne_empty_iff_nonempty.1 (diag_ne_bot (G := G) x y)
  rw [schema_eq_dom_of_mem ht]
  exact (mem_diag_iff.1 ht).1

theorem diag_eq_rmul (x y : ℕ) :
    diag G x y = (diag G x x).rmul (NamedTuple.constPair x y) := by
  apply ext_mem
  intro s
  rw [mem_diag_iff, mem_rmul_iff]
  constructor
  · rintro ⟨hsdom, hxy⟩
    have hxdom : x ∈ s.dom := hsdom ▸ Set.mem_insert x {y}
    obtain ⟨g, hgx⟩ := NamedTuple.mem_dom_iff.1 hxdom
    have hgy : g ∈ s.toPFun y := hxy ▸ hgx
    refine ⟨NamedTuple.single x g, ?_, ?_⟩
    · rw [mem_diag_self_iff, NamedTuple.dom_single]
    · apply NamedTuple.ext_mem
      intro z a
      simp only [NamedTuple.mem_toPFun_comp, NamedTuple.mem_toPFun_constPair,
        NamedTuple.mem_toPFun_single]
      constructor
      · intro ha
        have hz : z ∈ ({x, y} : Set ℕ) := hsdom ▸ NamedTuple.mem_dom_iff.2 ⟨a, ha⟩
        rcases hz with hzx | hzy
        · rw [hzx] at ha ⊢
          obtain rfl := NamedTuple.mem_unique hgx ha
          exact ⟨x, ⟨Or.inl rfl, rfl⟩, rfl, rfl⟩
        · have hzy' : z = y := hzy
          rw [hzy'] at ha ⊢
          obtain rfl := NamedTuple.mem_unique hgy ha
          exact ⟨x, ⟨Or.inr rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨_, ⟨rfl | rfl, rfl⟩, _, rfl⟩
        · exact hgx
        · exact hgy
  · rintro ⟨t, ht, rfl⟩
    have htdom : t.dom = {x} := mem_diag_self_iff.1 ht
    refine ⟨?_, ?_⟩
    · rw [NamedTuple.dom_comp, htdom, NamedTuple.preimage_constPair (Set.mem_singleton x)]
    · apply Part.ext
      intro a
      simp

/-! ### Orbital semilattice structure on tables -/

private theorem toPFun_restrict_of_mem {t : NamedTuple G} {Z : Set ℕ} {x : ℕ} (hx : x ∈ Z) :
    (t.restrict Z).toPFun x = t.toPFun x := by
  apply Part.ext
  intro g
  simp [hx]

private theorem comp_restrict_preimage (t : NamedTuple G) (f : NamedTuple ℕ) (Z : Set ℕ) :
    (t.comp f).restrict (f.preimage Z) = (t.restrict Z).comp f := by
  apply NamedTuple.ext_mem
  intro x g
  simp only [NamedTuple.mem_toPFun_restrict, NamedTuple.mem_preimage_iff,
    NamedTuple.mem_toPFun_comp]
  constructor
  · rintro ⟨⟨y₁, hy₁Z, hy₁⟩, y₂, hy₂, hgy₂⟩
    obtain rfl := NamedTuple.mem_unique hy₁ hy₂
    exact ⟨y₁, hy₁, hy₁Z, hgy₂⟩
  · rintro ⟨y, hy, hyZ, hgy⟩
    exact ⟨⟨y, hyZ, hy⟩, y, hy, hgy⟩

private theorem rmul_partialId_eq_self_of_schema_subset {T : Table G} {Y : Finset ℕ}
    (h : T.schema ⊆ (Y : Set ℕ)) : T.rmul (NamedTuple.partialId Y) = T := by
  apply ext_mem
  intro s
  rw [mem_rmul_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [NamedTuple.comp_partialId_eq_restrict,
      NamedTuple.restrict_eq_self_of_dom_subset ((schema_eq_dom_of_mem ht) ▸ h)]
    exact ht
  · intro hs
    refine ⟨s, hs, ?_⟩
    rw [NamedTuple.comp_partialId_eq_restrict,
      NamedTuple.restrict_eq_self_of_dom_subset ((schema_eq_dom_of_mem hs) ▸ h)]

private theorem rmul_empty_of_ne_bot {T : Table G} (hT : T ≠ ⊥) :
    T.rmul (NamedTuple.partialId ∅) = ⊤ := by
  obtain ⟨t₀, ht₀⟩ := ne_empty_iff_nonempty.1 hT
  apply ext_mem
  intro s
  simp only [mem_rmul_iff, NamedTuple.partialId_empty, NamedTuple.comp_empty, mem_top]
  exact ⟨fun ⟨_, _, hs⟩ ↦ hs, fun hs ↦ ⟨t₀, ht₀, hs⟩⟩

private theorem le_rmul_partialId_aux (T : Table G) (Y : Finset ℕ) :
    T ≤ T.rmul (NamedTuple.partialId Y) := by
  rw [le_iff_forall_restrict_mem]
  intro t ht
  have hne : T ≠ ⊥ := ne_empty_iff_nonempty.2 ⟨t, ht⟩
  rw [schema_rmul_of_ne_bot hne, NamedTuple.preimage_partialId, mem_rmul_iff]
  refine ⟨t, ht, ?_⟩
  rw [NamedTuple.comp_partialId_eq_restrict]
  apply NamedTuple.ext_mem
  intro x g
  simp only [NamedTuple.mem_toPFun_restrict, Set.mem_inter_iff, Finset.mem_coe,
    schema_eq_dom_of_mem ht, NamedTuple.mem_dom_iff]
  exact ⟨fun ⟨⟨hxY, _⟩, hg⟩ ↦ ⟨hxY, hg⟩, fun ⟨hxY, hg⟩ ↦ ⟨⟨hxY, ⟨g, hg⟩⟩, hg⟩⟩

private theorem rmul_mono_aux {T₁ T₂ : Table G} (f : NamedTuple ℕ) (h : T₁ ≤ T₂) :
    T₁.rmul f ≤ T₂.rmul f := by
  by_cases h₂ : T₂ = ⊥
  · have h₁ : T₁ = ⊥ := le_bot_iff.1 (h₂ ▸ h)
    rw [h₁, h₂]
  · rw [le_iff_forall_restrict_mem]
    rintro _ ⟨t, ht, rfl⟩
    rw [schema_rmul_of_ne_bot h₂, comp_restrict_preimage, mem_rmul_iff]
    exact ⟨t.restrict T₂.schema, (le_iff_forall_restrict_mem T₁ T₂).1 h t ht, rfl⟩

private theorem inf_rmul_partialId_aux {T₁ T₂ : Table G} {Y : Finset ℕ}
    (hY : T₁.schema ⊆ (Y : Set ℕ)) :
    (T₁ ⊓ T₂).rmul (NamedTuple.partialId Y) = T₁ ⊓ T₂.rmul (NamedTuple.partialId Y) := by
  apply le_antisymm
  · refine le_inf ?_ (rmul_mono_aux _ inf_le_right)
    have h₁ : (T₁ ⊓ T₂).rmul (NamedTuple.partialId Y) ≤ T₁.rmul (NamedTuple.partialId Y) :=
      rmul_mono_aux _ inf_le_left
    rwa [rmul_partialId_eq_self_of_schema_subset hY] at h₁
  · apply le_of_tuples_subset
    intro t ht
    rw [mem_tuples, mem_inf_iff] at ht
    obtain ⟨htdom, ht₁, ht₂⟩ := ht
    set t₁ : NamedTuple G := t.restrict T₁.schema
    have ht₁dom : t₁.dom = T₁.schema := (schema_eq_dom_of_mem ht₁).symm
    obtain ⟨t₂, ht₂mem, ht₂eq⟩ := mem_rmul_iff.1 ht₂
    rw [NamedTuple.comp_partialId_eq_restrict] at ht₂eq
    have ht₂dom : t₂.dom = T₂.schema := (schema_eq_dom_of_mem ht₂mem).symm
    have hsch₂ : (T₂.rmul (NamedTuple.partialId Y)).schema = (Y : Set ℕ) ∩ T₂.schema := by
      rw [schema_rmul_of_ne_bot (ne_empty_iff_nonempty.2 ⟨t₂, ht₂mem⟩),
        NamedTuple.preimage_partialId]
    have hcompat : ∀ x g₁ g₂, g₁ ∈ t₁.toPFun x → g₂ ∈ t₂.toPFun x → g₁ = g₂ := by
      intro x g₁ g₂ hg₁ hg₂
      have hx₁ : x ∈ T₁.schema := ht₁dom ▸ NamedTuple.mem_dom_iff.2 ⟨g₁, hg₁⟩
      have hxY : x ∈ (Y : Set ℕ) := hY hx₁
      have hg₁t : g₁ ∈ t.toPFun x := (NamedTuple.mem_toPFun_restrict t T₁.schema x g₁).1 hg₁ |>.2
      have hg₂r : g₂ ∈ (t₂.restrict (Y : Set ℕ)).toPFun x :=
        (NamedTuple.mem_toPFun_restrict t₂ (Y : Set ℕ) x g₂).2 ⟨hxY, hg₂⟩
      rw [← ht₂eq, NamedTuple.mem_toPFun_restrict] at hg₂r
      exact NamedTuple.mem_unique hg₁t hg₂r.2
    let t' : NamedTuple G := NamedTuple.unionLeft t₁ t₂
    have ht'_mem : t' ∈ T₁ ⊓ T₂ := by
      rw [mem_inf_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [NamedTuple.dom_unionLeft, ht₁dom, ht₂dom]
      · have hres₁ : t'.restrict T₁.schema = t₁ := by
          apply NamedTuple.ext_mem
          intro x g
          rw [NamedTuple.mem_toPFun_restrict, NamedTuple.mem_toPFun_unionLeft hcompat]
          constructor
          · rintro ⟨hx, hg | hg⟩
            · exact hg
            · obtain ⟨g₁, hg₁⟩ := NamedTuple.mem_dom_iff.1 (ht₁dom.symm ▸ hx)
              rwa [← hcompat x g₁ g hg₁ hg]
          · intro hg
            exact ⟨ht₁dom ▸ NamedTuple.mem_dom_iff.2 ⟨g, hg⟩, Or.inl hg⟩
        rwa [hres₁]
      · have hres₂ : t'.restrict T₂.schema = t₂ := by
          apply NamedTuple.ext_mem
          intro x g
          rw [NamedTuple.mem_toPFun_restrict, NamedTuple.mem_toPFun_unionLeft hcompat]
          constructor
          · rintro ⟨hx, hg | hg⟩
            · obtain ⟨g₂, hg₂⟩ := NamedTuple.mem_dom_iff.1 (ht₂dom.symm ▸ hx)
              rwa [hcompat x g g₂ hg hg₂]
            · exact hg
          · intro hg
            exact ⟨ht₂dom ▸ NamedTuple.mem_dom_iff.2 ⟨g, hg⟩, Or.inr hg⟩
        rwa [hres₂]
    rw [mem_tuples, mem_rmul_iff]
    refine ⟨t', ht'_mem, ?_⟩
    rw [NamedTuple.comp_partialId_eq_restrict]
    apply NamedTuple.ext_mem
    intro x g
    rw [NamedTuple.mem_toPFun_restrict, NamedTuple.mem_toPFun_unionLeft hcompat]
    constructor
    · intro hg
      have hx : x ∈ T₁.schema ∪ ((Y : Set ℕ) ∩ T₂.schema) := by
        rw [← hsch₂, ← htdom]
        exact NamedTuple.mem_dom_iff.2 ⟨g, hg⟩
      rcases hx with hx₁ | ⟨hxY, hx₂⟩
      · exact ⟨hY hx₁, Or.inl ((NamedTuple.mem_toPFun_restrict t T₁.schema x g).2 ⟨hx₁, hg⟩)⟩
      · have hgr : g ∈ (t.restrict (T₂.rmul (NamedTuple.partialId Y)).schema).toPFun x :=
          (NamedTuple.mem_toPFun_restrict _ _ x g).2 ⟨hsch₂.symm ▸ ⟨hxY, hx₂⟩, hg⟩
        rw [ht₂eq, NamedTuple.mem_toPFun_restrict] at hgr
        exact ⟨hxY, Or.inr hgr.2⟩
    · rintro ⟨hxY, hg | hg⟩
      · exact (NamedTuple.mem_toPFun_restrict t T₁.schema x g).1 hg |>.2
      · have hgr : g ∈ (t₂.restrict (Y : Set ℕ)).toPFun x :=
          (NamedTuple.mem_toPFun_restrict t₂ (Y : Set ℕ) x g).2 ⟨hxY, hg⟩
        rw [← ht₂eq, NamedTuple.mem_toPFun_restrict] at hgr
        exact hgr.2

private theorem eq_rmul_erase_inf_diag_aux [Nonempty G] {T : Table G} {x y : ℕ} {Y : Finset ℕ}
    (hT : T ≠ ⊥) (hTdiag : T ≤ diag G x y) (hxy : x ≠ y) (hY : (Y : Set ℕ) = T.schema) :
    T = T.rmul (NamedTuple.partialId (Y.erase y)) ⊓ diag G x y := by
  apply le_antisymm
  · exact le_inf (le_rmul_partialId_aux T (Y.erase y)) hTdiag
  · apply le_of_tuples_subset
    intro s hs
    rw [mem_tuples, mem_inf_iff] at hs
    obtain ⟨hsdom, hs₁, hs₂⟩ := hs
    have hxySub : ({x, y} : Set ℕ) ⊆ (Y : Set ℕ) := by
      rw [hY, ← schema_diag (G := G) x y]
      exact schema_subset_of_le hTdiag
    have hxY : x ∈ (Y : Set ℕ) := hxySub (Set.mem_insert x {y})
    have hyY : y ∈ (Y : Set ℕ) := hxySub (Set.mem_insert_of_mem x rfl)
    have hxErase : x ∈ ((Y.erase y : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_erase]
      exact ⟨hxY, hxy⟩
    have hschErase : (T.rmul (NamedTuple.partialId (Y.erase y))).schema =
        ((Y.erase y : Finset ℕ) : Set ℕ) := by
      rw [schema_rmul_of_ne_bot hT, NamedTuple.preimage_partialId, ← hY, Set.inter_eq_left]
      exact Finset.coe_subset.2 (Finset.erase_subset y Y)
    rw [hschErase] at hsdom hs₁
    rw [schema_diag] at hsdom hs₂
    obtain ⟨t, ht, hseq⟩ := mem_rmul_iff.1 hs₁
    rw [NamedTuple.comp_partialId_eq_restrict] at hseq
    have htdom : t.dom = (Y : Set ℕ) := hY.symm ▸ (schema_eq_dom_of_mem ht).symm
    have hsdomY : s.dom = (Y : Set ℕ) := by
      rw [hsdom, Finset.coe_erase]
      ext z
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      constructor
      · rintro (⟨hz, _⟩ | rfl | rfl)
        · exact hz
        · exact hxY
        · exact hyY
      · intro hz
        by_cases hzy : z = y
        · exact Or.inr (Or.inr hzy)
        · exact Or.inl ⟨hz, hzy⟩
    have hseq_at : ∀ z ∈ ((Y.erase y : Finset ℕ) : Set ℕ), s.toPFun z = t.toPFun z := by
      intro z hz
      calc
        s.toPFun z = (s.restrict ((Y.erase y : Finset ℕ) : Set ℕ)).toPFun z :=
          (toPFun_restrict_of_mem hz).symm
        _ = (t.restrict ((Y.erase y : Finset ℕ) : Set ℕ)).toPFun z := congrArg (·.toPFun z) hseq
        _ = t.toPFun z := toPFun_restrict_of_mem hz
    have hs_xy : s.toPFun x = s.toPFun y := by
      have hdiag := (mem_diag_iff.1 hs₂).2
      rwa [toPFun_restrict_of_mem (Set.mem_insert x {y}),
        toPFun_restrict_of_mem (Set.mem_insert_of_mem x rfl)] at hdiag
    have ht_xy : t.toPFun x = t.toPFun y := by
      have htdiag : t.restrict (diag G x y).schema ∈ diag G x y :=
        (le_iff_forall_restrict_mem T (diag G x y)).1 hTdiag t ht
      rw [schema_diag] at htdiag
      have hdiag := (mem_diag_iff.1 htdiag).2
      rwa [toPFun_restrict_of_mem (Set.mem_insert x {y}),
        toPFun_restrict_of_mem (Set.mem_insert_of_mem x rfl)] at hdiag
    have hst : s = t := by
      apply NamedTuple.ext
      funext z
      by_cases hzy : z = y
      · subst hzy
        rw [← hs_xy, hseq_at x hxErase, ht_xy]
      · by_cases hzY : z ∈ (Y : Set ℕ)
        · exact hseq_at z (by rw [Finset.coe_erase]; exact ⟨hzY, hzy⟩)
        · apply Part.ext
          intro g
          constructor
          · intro hg
            exact (hzY (hsdomY ▸ NamedTuple.mem_dom_iff.2 ⟨g, hg⟩)).elim
          · intro hg
            exact (hzY (htdom ▸ NamedTuple.mem_dom_iff.2 ⟨g, hg⟩)).elim
    exact hst ▸ ht

private theorem schema_eq_set_le_diag [Nonempty G] (T : Table G) :
    T.schema = {x : ℕ | T ≤ diag G x x} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    rw [le_iff_forall_restrict_mem]
    intro t ht
    rw [schema_diag, Set.pair_eq_singleton, mem_diag_self_iff, NamedTuple.dom_restrict,
      ← schema_eq_dom_of_mem ht]
    exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hx)
  · intro hle
    have hsub := schema_subset_of_le hle
    rw [schema_diag, Set.pair_eq_singleton] at hsub
    exact hsub rfl

/-- Theorem: for any nonempty type `G`, the table algebra `Table G` forms an orbital
semilattice. -/
noncomputable instance instOrbitalSemilattice (G : Type*) [Nonempty G] :
    OrbitalSemilattice (Table G) where
  rmul := Table.rmul
  diag := Table.diag G
  dom := Table.schema
  rmul_empty := by exact rmul_empty_of_ne_bot
  bot_rmul := Table.bot_rmul
  inf_rmul_partialId := by exact inf_rmul_partialId_aux
  le_rmul_partialId := by exact le_rmul_partialId_aux
  rmul_mono := by exact rmul_mono_aux
  eq_rmul_erase_inf_diag := by exact eq_rmul_erase_inf_diag_aux
  rmul_comp := Table.rmul_comp
  rmul_partialId_dom hY := by exact rmul_partialId_eq_self_of_schema_subset hY.symm.subset
  diag_self_ne_bot := Table.diag_self_ne_bot
  diag_eq_rmul := Table.diag_eq_rmul
  dom_rmul f hT := Table.schema_rmul_of_ne_bot hT f
  dom_finite hT := Table.schema_finite_of_nonempty (ne_empty_iff_nonempty.1 hT)
  dom_eq := by exact schema_eq_set_le_diag

@[simp]
theorem orbital_rmul [Nonempty G] (T : Table G) (f : NamedTuple ℕ) :
    OrbitalSemilattice.rmul T f = T.rmul f :=
  rfl

@[simp]
theorem orbital_diag [Nonempty G] (x y : ℕ) :
    (OrbitalSemilattice.diag x y : Table G) = diag G x y :=
  rfl

@[simp]
theorem orbital_dom [Nonempty G] (T : Table G) :
    OrbitalSemilattice.dom T = T.schema :=
  rfl

end Table

/-! ### Intended-domain non-vacuity sanity check -/

/-- Non-vacuity sanity check in `Table Bool`: the off-diagonal table `d_{01}` is nonzero and
strictly below the meet `d_{00} ⊓ d_{11}`. -/
theorem table_bool_nontrivial_diag :
    (OrbitalSemilattice.diag 0 1 : Table Bool) <
      OrbitalSemilattice.diag 0 0 ⊓ OrbitalSemilattice.diag 1 1 ∧
    (OrbitalSemilattice.diag 0 1 : Table Bool) ≠ ⊥ := by
  refine ⟨lt_iff_le_and_ne.2 ⟨?_, ?_⟩, Table.diag_ne_bot 0 1⟩
  · refine le_inf ?_ ?_
    · rw [← OrbitalSemilattice.mem_dom_iff, Table.orbital_dom, Table.orbital_diag,
        Table.schema_diag]
      exact Set.mem_insert 0 {1}
    · rw [← OrbitalSemilattice.mem_dom_iff, Table.orbital_dom, Table.orbital_diag,
        Table.schema_diag]
      exact Set.mem_insert_of_mem 0 rfl
  · intro heq
    let t : NamedTuple Bool := NamedTuple.pair 0 1 true false
    have hmem : t ∈ (OrbitalSemilattice.diag 0 0 ⊓ OrbitalSemilattice.diag 1 1 : Table Bool) := by
      rw [Table.mem_inf_iff, Table.orbital_diag, Table.orbital_diag, Table.schema_diag,
        Table.schema_diag, Set.pair_eq_singleton, Set.pair_eq_singleton]
      refine ⟨?_, ?_, ?_⟩
      · rw [NamedTuple.dom_pair, Set.singleton_union]
      · rw [Table.mem_diag_self_iff, NamedTuple.dom_restrict, NamedTuple.dom_pair]
        exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (Set.mem_insert 0 {1}))
      · rw [Table.mem_diag_self_iff, NamedTuple.dom_restrict, NamedTuple.dom_pair]
        exact Set.inter_eq_right.2 (Set.singleton_subset_iff.2 (Set.mem_insert_of_mem 0 rfl))
    rw [← heq, Table.orbital_diag, Table.mem_diag_iff] at hmem
    have h0 : true ∈ t.toPFun 0 :=
      (NamedTuple.mem_toPFun_pair (by decide : (0 : ℕ) ≠ 1) true false 0 true).2
        (Or.inl ⟨rfl, rfl⟩)
    have h1 : false ∈ t.toPFun 1 :=
      (NamedTuple.mem_toPFun_pair (by decide : (0 : ℕ) ≠ 1) true false 1 false).2
        (Or.inr ⟨rfl, rfl⟩)
    have h01 : true ∈ t.toPFun 1 := hmem.2 ▸ h0
    exact Bool.noConfusion (NamedTuple.mem_unique h01 h1)

end Papers.arxiv_2206_07790
