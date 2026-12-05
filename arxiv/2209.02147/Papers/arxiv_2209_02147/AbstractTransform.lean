module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Schöpp, Chuangjie Xu, "Inferring
   Region Types via an Abstract Notion of Environment Transformation", arXiv:2209.02147,
   https://arxiv.org/abs/2209.02147. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Papers.arxiv_2209_02147.FieldGraph

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Typing Environments, Atoms, Terms, and Abstract Transformations

This module formalizes Section 3.1 (`sec:type:env`, `main.tex:437-447`) and Section 3.2
(`sec:trans:def`, `main.tex:449-528`) of Ulrich Schöpp and Chuangjie Xu,
*Inferring Region Types via an Abstract Notion of Environment Transformation* (`arXiv:2209.02147`).

## Main definitions

- `Papers.arxiv_2209_02147.FieldEnv`: field typings mapping valid `(A, f)` (`f ∈ flds A`)
  to sets of atomic types (`main.tex:442-444`), forming a `CompleteLattice`.
- `Papers.arxiv_2209_02147.Env`: typing environments `(vpart, fpart)` (`main.tex:444-446`),
  forming a `CompleteLattice`.
- `Papers.arxiv_2209_02147.Base`, `Papers.arxiv_2209_02147.Atom`,
  `Papers.arxiv_2209_02147.NonemptyAtom`, `Papers.arxiv_2209_02147.Term`:
  generalized access graphs `b.G` and formal disjunctions of atoms (Definition `def:term`,
  `main.tex:467-485`).
- `Papers.arxiv_2209_02147.AbstractTransform`: abstract transformations represented via their
  canonical total function on variable keys and nonempty access graph keys with finite non-trivial
  domain (`main.tex:501-528`), with `empty` (`[]`), `bot` (`⊥`), `join` (`∨`), and `dropVars`.
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Section 3.1: Types and Environments -/

/-- A field typing assigns to each atomic type `A` and valid field `f ∈ flds A` a set of
atomic types (`main.tex:442-444`). -/
@[ext]
structure FieldEnv (Typ Fld : Type*) (flds : Typ → Set Fld) where
  /-- Type set assigned to a valid field `A.f` (`f ∈ flds A`). -/
  val : (A : Typ) → (f : Fld) → f ∈ flds A → Set Typ

namespace FieldEnv

variable {Typ Fld : Type*} {flds : Typ → Set Fld}

/-- Totalized lookup of field `A.f`: returns `F.val A f h` when `f ∈ flds A` and `∅` otherwise
(`main.tex:442, 600`). -/
def lookup (F : FieldEnv Typ Fld flds) (A : Typ) (f : Fld) : Set Typ :=
  ⋃ (h : f ∈ flds A), F.val A f h

/-- Lookup of a valid field `f ∈ flds A` returns its stored type set. -/
theorem lookup_of_mem (F : FieldEnv Typ Fld flds) {A : Typ} {f : Fld} (h : f ∈ flds A) :
    F.lookup A f = F.val A f h := by
  ext C
  simp [lookup, h]

/-- Lookup of an invalid field `f ∉ flds A` returns the empty type `⊥`. -/
theorem lookup_of_not_mem (F : FieldEnv Typ Fld flds) {A : Typ} {f : Fld} (h : f ∉ flds A) :
    F.lookup A f = ∅ := by
  ext C
  simp [lookup, h]

/-- Characterization of membership in `F.lookup A f`. -/
theorem mem_lookup_iff (F : FieldEnv Typ Fld flds) {A : Typ} {f : Fld} {C : Typ} :
    C ∈ F.lookup A f ↔ ∃ h : f ∈ flds A, C ∈ F.val A f h := by
  simp [lookup]

/-- Any type in `F.lookup A f` witnesses `f ∈ flds A`. -/
theorem mem_flds_of_mem_lookup {F : FieldEnv Typ Fld flds} {A : Typ} {f : Fld} {C : Typ}
    (h : C ∈ F.lookup A f) : f ∈ flds A :=
  (F.mem_lookup_iff.mp h).1

instance instCompleteLattice : CompleteLattice (FieldEnv Typ Fld flds) where
  le F₁ F₂ := ∀ A f h, F₁.val A f h ⊆ F₂.val A f h
  le_refl _ _ _ _ := Set.Subset.rfl
  le_trans _ _ _ h₁ h₂ A f hf := Set.Subset.trans (h₁ A f hf) (h₂ A f hf)
  le_antisymm _ _ h₁ h₂ := FieldEnv.ext (funext fun A ↦ funext fun f ↦ funext fun hf ↦
    Set.Subset.antisymm (h₁ A f hf) (h₂ A f hf))
  sup F₁ F₂ := ⟨fun A f h ↦ F₁.val A f h ∪ F₂.val A f h⟩
  le_sup_left _ _ _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ A f hf := Set.union_subset (h₁ A f hf) (h₂ A f hf)
  inf F₁ F₂ := ⟨fun A f h ↦ F₁.val A f h ∩ F₂.val A f h⟩
  inf_le_left _ _ _ _ _ := Set.inter_subset_left
  inf_le_right _ _ _ _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ A f hf := Set.subset_inter (h₁ A f hf) (h₂ A f hf)
  sSup S := ⟨fun A f h ↦ ⋃ F ∈ S, F.val A f h⟩
  isLUB_sSup S := by
    refine ⟨fun F hF A f hf x hx ↦ Set.mem_biUnion hF hx,
      fun G hG A f hf x hx ↦ ?_⟩
    rcases Set.mem_iUnion₂.mp hx with ⟨F, hF, hxF⟩
    exact hG hF A f hf hxF
  sInf S := ⟨fun A f h ↦ ⋂ F ∈ S, F.val A f h⟩
  isGLB_sInf S := by
    refine ⟨fun F hF A f hf x hx ↦ Set.mem_iInter₂.mp hx F hF,
      fun G hG A f hf x hx ↦ Set.mem_iInter₂.mpr fun F hF ↦ hG hF A f hf hx⟩
  top := ⟨fun _ _ _ ↦ Set.univ⟩
  le_top _ _ _ _ _ _ := Set.mem_univ _
  bot := ⟨fun _ _ _ ↦ ∅⟩
  bot_le _ _ _ _ _ h := False.elim h

@[simp]
lemma bot_val (A : Typ) (f : Fld) (h : f ∈ flds A) :
    (⊥ : FieldEnv Typ Fld flds).val A f h = ∅ := by rfl

@[simp]
lemma bot_lookup (A : Typ) (f : Fld) :
    (⊥ : FieldEnv Typ Fld flds).lookup A f = ∅ := by
  ext C
  simp [lookup]

@[simp]
lemma sup_val (F₁ F₂ : FieldEnv Typ Fld flds) (A : Typ) (f : Fld) (h : f ∈ flds A) :
    (F₁ ⊔ F₂).val A f h = F₁.val A f h ∪ F₂.val A f h := by rfl

/-- Monotonicity of `FieldEnv.lookup`. -/
lemma lookup_mono {F₁ F₂ : FieldEnv Typ Fld flds} (h : F₁ ≤ F₂) (A : Typ) (f : Fld) :
    F₁.lookup A f ⊆ F₂.lookup A f := by
  intro C hC
  rcases F₁.mem_lookup_iff.mp hC with ⟨hf, hmem⟩
  exact F₂.mem_lookup_iff.mpr ⟨hf, h A f hf hmem⟩

/-- Order on field environments expressed via `lookup`. -/
lemma le_iff_lookup {F₁ F₂ : FieldEnv Typ Fld flds} :
    F₁ ≤ F₂ ↔ ∀ A f, F₁.lookup A f ⊆ F₂.lookup A f := by
  constructor
  · intro h A f
    exact lookup_mono h A f
  · intro h A f hf C hC
    have hmem : C ∈ F₂.lookup A f := h A f (F₁.mem_lookup_iff.mpr ⟨hf, hC⟩)
    rw [F₂.lookup_of_mem hf] at hmem
    exact hmem

/-- Finiteness of field environments when `Typ` and `Fld` are finite. -/
instance instFinite [Finite Typ] [Finite Fld] : Finite (FieldEnv Typ Fld flds) := by
  classical
  have : Fintype Typ := Fintype.ofFinite Typ
  have : Fintype Fld := Fintype.ofFinite Fld
  refine Finite.of_injective
    (fun F : FieldEnv Typ Fld flds ↦ fun p : Typ × Fld ↦ F.lookup p.1 p.2) ?_
  intro F₁ F₂ h
  ext A f hf C
  have hEq := congrFun h (A, f)
  simp only [lookup_of_mem _ hf] at hEq
  rw [hEq]

end FieldEnv

/-- A typing environment (`main.tex:444-446`) pairs a variable typing `vpart : Var → Set Typ`
with a field typing `fpart : FieldEnv Typ Fld flds`. -/
@[ext]
structure Env (Var Typ Fld : Type*) (flds : Typ → Set Fld) where
  /-- Variable typing component `env|_v`. -/
  vpart : Var → Set Typ
  /-- Field typing component `env|_f`. -/
  fpart : FieldEnv Typ Fld flds

namespace Env

variable {Var Typ Fld : Type*} {flds : Typ → Set Fld}

/-- Lookup of field `A.f` in an environment, returning `∅` when `f ∉ flds A`. -/
def lookupField (env : Env Var Typ Fld flds) (A : Typ) (f : Fld) : Set Typ :=
  env.fpart.lookup A f

@[simp]
lemma lookupField_eq (env : Env Var Typ Fld flds) (A : Typ) (f : Fld) :
    env.lookupField A f = env.fpart.lookup A f := by rfl

/-- Combining a variable typing `V` and a field typing `F` into `(V, F)` (`main.tex:444`). -/
def ofParts (V : Var → Set Typ) (F : FieldEnv Typ Fld flds) : Env Var Typ Fld flds :=
  ⟨V, F⟩

@[simp]
lemma ofParts_vpart (V : Var → Set Typ) (F : FieldEnv Typ Fld flds) :
    (ofParts V F).vpart = V := by rfl

@[simp]
lemma ofParts_fpart (V : Var → Set Typ) (F : FieldEnv Typ Fld flds) :
    (ofParts V F).fpart = F := by rfl

instance instCompleteLattice : CompleteLattice (Env Var Typ Fld flds) where
  le e₁ e₂ := (∀ x, e₁.vpart x ⊆ e₂.vpart x) ∧ e₁.fpart ≤ e₂.fpart
  le_refl _ := ⟨fun _ ↦ Set.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨fun x ↦ Set.Subset.trans (h₁.1 x) (h₂.1 x), le_trans h₁.2 h₂.2⟩
  le_antisymm _ _ h₁ h₂ := Env.ext (funext fun x ↦ Set.Subset.antisymm (h₁.1 x) (h₂.1 x))
    (le_antisymm h₁.2 h₂.2)
  sup e₁ e₂ := ⟨fun x ↦ e₁.vpart x ∪ e₂.vpart x, e₁.fpart ⊔ e₂.fpart⟩
  le_sup_left _ _ := ⟨fun _ ↦ Set.subset_union_left, le_sup_left⟩
  le_sup_right _ _ := ⟨fun _ ↦ Set.subset_union_right, le_sup_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨fun x ↦ Set.union_subset (h₁.1 x) (h₂.1 x), sup_le h₁.2 h₂.2⟩
  inf e₁ e₂ := ⟨fun x ↦ e₁.vpart x ∩ e₂.vpart x, e₁.fpart ⊓ e₂.fpart⟩
  inf_le_left _ _ := ⟨fun _ ↦ Set.inter_subset_left, inf_le_left⟩
  inf_le_right _ _ := ⟨fun _ ↦ Set.inter_subset_right, inf_le_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨fun x ↦ Set.subset_inter (h₁.1 x) (h₂.1 x), le_inf h₁.2 h₂.2⟩
  sSup S := ⟨fun x ↦ ⋃ e ∈ S, e.vpart x, sSup (Env.fpart '' S)⟩
  isLUB_sSup S := by
    refine ⟨fun e he ↦ ⟨fun x a ha ↦ Set.mem_biUnion he ha, le_sSup ⟨e, he, rfl⟩⟩,
      fun u hu ↦ ⟨fun x a ha ↦ ?_, sSup_le ?_⟩⟩
    · rcases Set.mem_iUnion₂.mp ha with ⟨e, he, hae⟩
      exact (hu he).1 x hae
    · rintro _ ⟨e, he, rfl⟩
      exact (hu he).2
  sInf S := ⟨fun x ↦ ⋂ e ∈ S, e.vpart x, sInf (Env.fpart '' S)⟩
  isGLB_sInf S := by
    refine ⟨fun e he ↦ ⟨fun x a ha ↦ Set.mem_iInter₂.mp ha e he, sInf_le ⟨e, he, rfl⟩⟩,
      fun l hl ↦ ⟨fun x a ha ↦ Set.mem_iInter₂.mpr fun e he ↦ (hl he).1 x ha, le_sInf ?_⟩⟩
    rintro _ ⟨e, he, rfl⟩
    exact (hl he).2
  top := ⟨fun _ ↦ Set.univ, ⊤⟩
  le_top _ := ⟨fun _ _ _ ↦ Set.mem_univ _, le_top⟩
  bot := ⟨fun _ ↦ ∅, ⊥⟩
  bot_le _ := ⟨fun _ _ h ↦ False.elim h, bot_le⟩

@[simp]
lemma sup_vpart (e₁ e₂ : Env Var Typ Fld flds) (x : Var) :
    (e₁ ⊔ e₂).vpart x = e₁.vpart x ∪ e₂.vpart x := by rfl

@[simp]
lemma sup_fpart (e₁ e₂ : Env Var Typ Fld flds) :
    (e₁ ⊔ e₂).fpart = e₁.fpart ⊔ e₂.fpart := by rfl

@[simp]
lemma bot_vpart (x : Var) : (⊥ : Env Var Typ Fld flds).vpart x = ∅ := by rfl

@[simp]
lemma bot_fpart : (⊥ : Env Var Typ Fld flds).fpart = ⊥ := by rfl

/-- Characterization of the partial order `⊑` on typing environments (`main.tex:444`). -/
lemma le_iff {e₁ e₂ : Env Var Typ Fld flds} :
    e₁ ≤ e₂ ↔ (∀ x, e₁.vpart x ⊆ e₂.vpart x) ∧ e₁.fpart ≤ e₂.fpart := by rfl

end Env

/-! ### Section 3.2: Atoms, Terms, and Abstract Transformations -/

/-- Base of an atom (`main.tex:469-471`): either a variable `x ∈ Var` or an atomic type
`A ∈ Typ`. -/
inductive Base (Var Typ : Type*)
  /-- Variable base `x`. -/
  | var : Var → Base Var Typ
  /-- Atomic type base `A`. -/
  | typ : Typ → Base Var Typ
  deriving DecidableEq

namespace Base

instance instFinite {Var Typ : Type*} [Finite Var] [Finite Typ] : Finite (Base Var Typ) := by
  classical
  have : Fintype Var := Fintype.ofFinite Var
  have : Fintype Typ := Fintype.ofFinite Typ
  refine Finite.of_injective
    (fun b : Base Var Typ ↦ match b with | .var x => Sum.inl x | .typ A => Sum.inr A) ?_
  intro a b h
  cases a <;> cases b <;> simp_all

end Base

/-- An atom `b.G` (Definition `def:term`, `main.tex:467-474`) is a generalized access graph whose
base `b` is a variable or an atomic type and whose graph `G` is a field graph. -/
@[ext]
structure Atom (Var Typ Fld : Type*) where
  /-- Base variable or atomic type `b`. -/
  base : Base Var Typ
  /-- Field graph `G`. -/
  graph : FieldGraph Fld
  deriving DecidableEq

/-- A nonempty atom `b.G` (key of a constraint, Definition `def:const`, `main.tex:494-497`)
whose field graph `G` is nonempty. -/
@[ext]
structure NonemptyAtom (Var Typ Fld : Type*) where
  /-- Base variable or atomic type `b`. -/
  base : Base Var Typ
  /-- Nonempty field graph `G`. -/
  graph : NonemptyFieldGraph Fld
  deriving DecidableEq

namespace Atom

/-- Variable atom `x.ε`. -/
def ofVar {Var Typ Fld : Type*} (x : Var) : Atom Var Typ Fld :=
  ⟨.var x, .empty⟩

@[simp]
lemma ofVar_base {Var Typ Fld : Type*} (x : Var) :
    (ofVar x : Atom Var Typ Fld).base = .var x := by rfl

@[simp]
lemma ofVar_graph {Var Typ Fld : Type*} (x : Var) :
    (ofVar x : Atom Var Typ Fld).graph = .empty := by rfl

/-- Atomic type atom `A.ε`. -/
def ofTyp {Var Typ Fld : Type*} (A : Typ) : Atom Var Typ Fld :=
  ⟨.typ A, .empty⟩

@[simp]
lemma ofTyp_base {Var Typ Fld : Type*} (A : Typ) :
    (ofTyp A : Atom Var Typ Fld).base = .typ A := by rfl

@[simp]
lemma ofTyp_graph {Var Typ Fld : Type*} (A : Typ) :
    (ofTyp A : Atom Var Typ Fld).graph = .empty := by rfl

/-- Single-field variable atom `x.f`. -/
def varField {Var Typ Fld : Type*} (x : Var) (f : Fld) : Atom Var Typ Fld :=
  ⟨.var x, .single f⟩

@[simp]
lemma varField_base {Var Typ Fld : Type*} (x : Var) (f : Fld) :
    (varField x f : Atom Var Typ Fld).base = .var x := by rfl

@[simp]
lemma varField_graph {Var Typ Fld : Type*} (x : Var) (f : Fld) :
    (varField x f : Atom Var Typ Fld).graph = .single f := by rfl

/-- Single-field type atom `A.f`. -/
def typField {Var Typ Fld : Type*} (A : Typ) (f : Fld) : Atom Var Typ Fld :=
  ⟨.typ A, .single f⟩

@[simp]
lemma typField_base {Var Typ Fld : Type*} (A : Typ) (f : Fld) :
    (typField A f : Atom Var Typ Fld).base = .typ A := by rfl

@[simp]
lemma typField_graph {Var Typ Fld : Type*} (A : Typ) (f : Fld) :
    (typField A f : Atom Var Typ Fld).graph = .single f := by rfl

/-- Concatenation of an atom `b.G₁` with a field graph `G₂`: `(b.G₁).G₂ := b.(G₁.G₂)`. -/
def concat {Var Typ Fld : Type*} [DecidableEq Fld]
    (α : Atom Var Typ Fld) (G : FieldGraph Fld) : Atom Var Typ Fld :=
  ⟨α.base, α.graph.concat G⟩

@[simp]
lemma concat_base {Var Typ Fld : Type*} [DecidableEq Fld]
    (α : Atom Var Typ Fld) (G : FieldGraph Fld) :
    (α.concat G).base = α.base := by rfl

@[simp]
lemma concat_graph {Var Typ Fld : Type*} [DecidableEq Fld]
    (α : Atom Var Typ Fld) (G : FieldGraph Fld) :
    (α.concat G).graph = α.graph.concat G := by rfl

/-- Concatenation of an atom `b.G₁` with a nonempty field graph `g₂`, producing a nonempty atom. -/
def concatNonempty {Var Typ Fld : Type*} [DecidableEq Fld]
    (α : Atom Var Typ Fld) (g : NonemptyFieldGraph Fld) : NonemptyAtom Var Typ Fld :=
  ⟨α.base, α.graph.concatNonempty g⟩

@[simp]
lemma concatNonempty_base {Var Typ Fld : Type*} [DecidableEq Fld]
    (α : Atom Var Typ Fld) (g : NonemptyFieldGraph Fld) :
    (α.concatNonempty g).base = α.base := by rfl

@[simp]
lemma concatNonempty_graph {Var Typ Fld : Type*} [DecidableEq Fld]
    (α : Atom Var Typ Fld) (g : NonemptyFieldGraph Fld) :
    (α.concatNonempty g).graph = α.graph.concatNonempty g := by rfl

@[simp]
lemma concat_empty {Var Typ Fld : Type*} [DecidableEq Fld] (α : Atom Var Typ Fld) :
    α.concat .empty = α := by
  cases α
  simp [concat]

/-- Associativity of concatenating an atom with two field graphs. -/
lemma concat_concat {Var Typ Fld : Type*} [DecidableEq Fld]
    (α : Atom Var Typ Fld) (G₁ G₂ : FieldGraph Fld) :
    (α.concat G₁).concat G₂ = α.concat (G₁.concat G₂) := by
  cases α
  simp [concat, FieldGraph.concat_assoc]

instance instFinite {Var Typ Fld : Type*} [Finite Var] [Finite Typ] [Finite Fld] :
    Finite (Atom Var Typ Fld) := by
  refine Finite.of_injective (fun α : Atom Var Typ Fld ↦ (α.base, α.graph)) ?_
  intro a b h
  cases a; cases b
  cases h
  rfl

end Atom

namespace NonemptyAtom

/-- Coercion from a nonempty atom `b.⟨h, E, t⟩` to a general atom `b.G`. -/
def toAtom {Var Typ Fld : Type*} (κ : NonemptyAtom Var Typ Fld) : Atom Var Typ Fld :=
  ⟨κ.base, .nonempty κ.graph⟩

/-- Single-field variable constraint key `x.f`. -/
def varField {Var Typ Fld : Type*} (x : Var) (f : Fld) : NonemptyAtom Var Typ Fld :=
  ⟨.var x, NonemptyFieldGraph.single f⟩

@[simp]
lemma varField_base {Var Typ Fld : Type*} (x : Var) (f : Fld) :
    (varField x f : NonemptyAtom Var Typ Fld).base = .var x := by rfl

@[simp]
lemma varField_graph {Var Typ Fld : Type*} (x : Var) (f : Fld) :
    (varField x f : NonemptyAtom Var Typ Fld).graph = NonemptyFieldGraph.single f := by rfl

/-- Single-field type constraint key `A.f`. -/
def typField {Var Typ Fld : Type*} (A : Typ) (f : Fld) : NonemptyAtom Var Typ Fld :=
  ⟨.typ A, NonemptyFieldGraph.single f⟩

@[simp]
lemma typField_base {Var Typ Fld : Type*} (A : Typ) (f : Fld) :
    (typField A f : NonemptyAtom Var Typ Fld).base = .typ A := by rfl

@[simp]
lemma typField_graph {Var Typ Fld : Type*} (A : Typ) (f : Fld) :
    (typField A f : NonemptyAtom Var Typ Fld).graph = NonemptyFieldGraph.single f := by rfl

@[simp]
lemma toAtom_concatNonempty {Var Typ Fld : Type*} [DecidableEq Fld]
    (α : Atom Var Typ Fld) (g : NonemptyFieldGraph Fld) :
    (α.concatNonempty g).toAtom = α.concat (.nonempty g) := by
  cases α
  simp [toAtom, Atom.concatNonempty, Atom.concat]

instance instFinite {Var Typ Fld : Type*} [Finite Var] [Finite Typ] [Finite Fld] :
    Finite (NonemptyAtom Var Typ Fld) := by
  refine Finite.of_injective (fun κ : NonemptyAtom Var Typ Fld ↦ (κ.base, κ.graph)) ?_
  intro a b h
  cases a; cases b
  cases h
  rfl

end NonemptyAtom

/-- A term (`main.tex:473-485`) is a finite set (formal disjunction) of atoms. -/
abbrev Term (Var Typ Fld : Type*) := Finset (Atom Var Typ Fld)

namespace Term

/-- Concatenation of a term `u` with a field graph `G` (`main.tex:478-482`):
`(⋁ b_i.G_i).G := ⋁ b_i.(G_i.G)`. -/
def concat {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (u : Term Var Typ Fld) (G : FieldGraph Fld) : Term Var Typ Fld :=
  u.image (fun α ↦ α.concat G)

/-- Concatenation of a term `u` with a nonempty field graph `g`, yielding a finite set of
nonempty constraint keys. -/
def concatNonempty {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (u : Term Var Typ Fld) (g : NonemptyFieldGraph Fld) : Finset (NonemptyAtom Var Typ Fld) :=
  u.image (fun α ↦ α.concatNonempty g)

/-- Membership characterization for `Term.concat`. -/
lemma mem_concat_iff {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    {u : Term Var Typ Fld} {G : FieldGraph Fld} {β : Atom Var Typ Fld} :
    β ∈ concat u G ↔ ∃ α ∈ u, α.concat G = β :=
  Finset.mem_image

/-- Membership characterization for `Term.concatNonempty`. -/
lemma mem_concatNonempty_iff {Var Typ Fld : Type*}
    [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    {u : Term Var Typ Fld} {g : NonemptyFieldGraph Fld} {κ : NonemptyAtom Var Typ Fld} :
    κ ∈ concatNonempty u g ↔ ∃ α ∈ u, α.concatNonempty g = κ :=
  Finset.mem_image

@[simp]
lemma empty_concat {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (G : FieldGraph Fld) :
    concat (∅ : Term Var Typ Fld) G = ∅ := by
  simp [concat]

@[simp]
lemma singleton_concat {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (α : Atom Var Typ Fld) (G : FieldGraph Fld) :
    concat ({α} : Term Var Typ Fld) G = {α.concat G} := by
  simp [concat]

@[simp]
lemma empty_concatNonempty {Var Typ Fld : Type*}
    [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (g : NonemptyFieldGraph Fld) :
    concatNonempty (∅ : Term Var Typ Fld) g = ∅ := by
  simp [concatNonempty]

@[simp]
lemma singleton_concatNonempty {Var Typ Fld : Type*}
    [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (α : Atom Var Typ Fld) (g : NonemptyFieldGraph Fld) :
    concatNonempty ({α} : Term Var Typ Fld) g = {α.concatNonempty g} := by
  simp [concatNonempty]

@[simp]
lemma concat_empty {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (u : Term Var Typ Fld) :
    concat u .empty = u := by
  ext α
  simp [concat]

/-- Distributivity of `Term.concat` over term join. -/
lemma union_concat {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (u v : Term Var Typ Fld) (G : FieldGraph Fld) :
    concat (u ∪ v) G = concat u G ∪ concat v G := by
  simp [concat, Finset.image_union]

/-- Monotonicity of `Term.concat`. -/
lemma concat_mono {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    {u v : Term Var Typ Fld} (h : u ⊆ v) (G : FieldGraph Fld) :
    concat u G ⊆ concat v G :=
  Finset.image_subset_image h

/-- Monotonicity of `Term.concatNonempty`. -/
lemma concatNonempty_mono {Var Typ Fld : Type*}
    [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    {u v : Term Var Typ Fld} (h : u ⊆ v) (g : NonemptyFieldGraph Fld) :
    concatNonempty u g ⊆ concatNonempty v g :=
  Finset.image_subset_image h

/-- Associativity of term concatenation with field graphs. -/
lemma concat_concat {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (u : Term Var Typ Fld) (G₁ G₂ : FieldGraph Fld) :
    concat (concat u G₁) G₂ = concat u (G₁.concat G₂) := by
  ext β
  simp only [mem_concat_iff]
  constructor
  · rintro ⟨γ, ⟨α, hα, rfl⟩, rfl⟩
    exact ⟨α, hα, (Atom.concat_concat α G₁ G₂).symm⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨α.concat G₁, ⟨α, hα, rfl⟩, Atom.concat_concat α G₁ G₂⟩

end Term

/-- An abstract transformation (Definition at `main.tex:501-528`), represented canonically as
its induced total function from variable keys and nonempty access graph keys to terms, with
finite non-identity assignment domain and finite non-bottom constraint domain. -/
@[ext]
structure AbstractTransform (Var Typ Fld : Type*) where
  /-- Assignment map `σ(x)` (`x` if `x ∉ dom(σ)`). -/
  assign : Var → Term Var Typ Fld
  /-- Constraint map `σ(κ)` (`⊥` if `κ ∉ dom(σ)`). -/
  constr : NonemptyAtom Var Typ Fld → Term Var Typ Fld
  /-- Only finitely many variables have non-identity assignments `σ(x) ≠ {x}`. -/
  finite_assign : Set.Finite { x | assign x ≠ {Atom.ofVar x} }
  /-- Only finitely many nonempty access graphs have non-bottom constraints `σ(κ) ≠ ∅`. -/
  finite_constr : Set.Finite { κ | constr κ ≠ ∅ }

namespace AbstractTransform

variable {Var Typ Fld : Type*}

/-- The variable domain of `σ`: variables `x` with non-identity assignment `x :↦ u` (`u ≠ x`). -/
def assignDom (σ : AbstractTransform Var Typ Fld) : Set Var :=
  { x | σ.assign x ≠ {Atom.ofVar x} }

/-- The constraint domain of `σ`: nonempty access graphs `κ` with non-bottom constraint
`κ :≥ v` (`v ≠ ⊥`). -/
def constrDom (σ : AbstractTransform Var Typ Fld) : Set (NonemptyAtom Var Typ Fld) :=
  { κ | σ.constr κ ≠ ∅ }

/-- The empty abstract transformation `[]` (`main.tex:527`): maps every variable `x` to `x`
and every constraint key `κ` to `⊥`. -/
def empty : AbstractTransform Var Typ Fld where
  assign x := {Atom.ofVar x}
  constr _ := ∅
  finite_assign := by simp
  finite_constr := by simp

@[simp]
lemma empty_assign (x : Var) : (empty : AbstractTransform Var Typ Fld).assign x = {Atom.ofVar x} :=
  by rfl

@[simp]
lemma empty_constr (κ : NonemptyAtom Var Typ Fld) :
    (empty : AbstractTransform Var Typ Fld).constr κ = ∅ := by rfl

/-- The bottom abstract transformation `⊥` (`main.tex:527, 976`), assigning every variable to `⊥`
and all constraint keys to `⊥`. Requires finite `Var` so that the set of assignments is finite. -/
def bot [Finite Var] : AbstractTransform Var Typ Fld where
  assign _ := ∅
  constr _ := ∅
  finite_assign := Set.toFinite _
  finite_constr := by simp

@[simp]
lemma bot_assign [Finite Var] (x : Var) :
    (bot : AbstractTransform Var Typ Fld).assign x = ∅ := by rfl

@[simp]
lemma bot_constr [Finite Var] (κ : NonemptyAtom Var Typ Fld) :
    (bot : AbstractTransform Var Typ Fld).constr κ = ∅ := by rfl

/-- Single-variable assignment transformation `[x :↦ u]` (omitted if `u = {x}`). -/
def singleAssign [DecidableEq Var] (x : Var) (u : Term Var Typ Fld) :
    AbstractTransform Var Typ Fld where
  assign y := if y = x then u else {Atom.ofVar y}
  constr _ := ∅
  finite_assign := by
    refine (Set.finite_singleton x).subset ?_
    intro y hy
    simp only [Set.mem_ofPred_eq] at hy
    by_contra hne
    have hne' : y ≠ x := hne
    simp [hne'] at hy
  finite_constr := by simp

@[simp]
lemma singleAssign_assign [DecidableEq Var] (x y : Var) (u : Term Var Typ Fld) :
    (singleAssign x u).assign y = if y = x then u else {Atom.ofVar y} := by rfl

lemma singleAssign_assign_self [DecidableEq Var] (x : Var) (u : Term Var Typ Fld) :
    (singleAssign x u).assign x = u := by simp

lemma singleAssign_assign_ne [DecidableEq Var] {x y : Var} (h : y ≠ x) (u : Term Var Typ Fld) :
    (singleAssign x u).assign y = {Atom.ofVar y} := by simp [h]

@[simp]
lemma singleAssign_constr [DecidableEq Var] (x : Var) (u : Term Var Typ Fld)
    (κ : NonemptyAtom Var Typ Fld) :
    (singleAssign x u).constr κ = ∅ := by rfl

/-- Single-constraint transformation `[κ :≥ u]` (omitted if `u = ∅`). -/
def singleConstr [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (κ : NonemptyAtom Var Typ Fld) (u : Term Var Typ Fld) :
    AbstractTransform Var Typ Fld where
  assign x := {Atom.ofVar x}
  constr κ' := if κ' = κ then u else ∅
  finite_assign := by simp
  finite_constr := by
    refine (Set.finite_singleton κ).subset ?_
    intro κ' hκ'
    simp only [Set.mem_ofPred_eq] at hκ'
    by_contra hne
    have hne' : κ' ≠ κ := hne
    simp [hne'] at hκ'

@[simp]
lemma singleConstr_assign [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (κ : NonemptyAtom Var Typ Fld) (u : Term Var Typ Fld) (x : Var) :
    (singleConstr κ u).assign x = {Atom.ofVar x} := by rfl

@[simp]
lemma singleConstr_constr [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (κ κ' : NonemptyAtom Var Typ Fld) (u : Term Var Typ Fld) :
    (singleConstr κ u).constr κ' = if κ' = κ then u else ∅ := by rfl

lemma singleConstr_constr_self [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (κ : NonemptyAtom Var Typ Fld) (u : Term Var Typ Fld) :
    (singleConstr κ u).constr κ = u := by simp

private lemma list_lookup_eq_none_of_not_mem_map_fst [DecidableEq Var]
    {α : Type*} : ∀ (ps : List (Var × α)) {x : Var}, x ∉ ps.map Prod.fst → ps.lookup x = none
  | [], _, _ => rfl
  | (k, v) :: rest, x, hnot => by
    have hne : (x == k) = false := by
      simp only [beq_eq_false_iff_ne]
      intro hEq
      exact hnot (by simp [hEq])
    simp only [List.lookup, hne]
    exact list_lookup_eq_none_of_not_mem_map_fst rest (fun hmem ↦ hnot (by simp [hmem]))

/-- Simultaneous multi-variable assignment transformation from a list of `(x, u)` pairs
(earlier entries take precedence when keys coincide; for distinct keys, assigns each `x_i :↦ u_i`).
Used for method call parameter binding `[this :↦ x, args :↦ ȳ]` (`main.tex:795`). -/
def ofAssignList [DecidableEq Var] (ps : List (Var × Term Var Typ Fld)) :
    AbstractTransform Var Typ Fld where
  assign x := (ps.lookup x).getD {Atom.ofVar x}
  constr _ := ∅
  finite_assign := by
    refine (ps.map Prod.fst).finite_toSet.subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hnot
    have hnone := list_lookup_eq_none_of_not_mem_map_fst ps hnot
    simp [hnone] at hx
  finite_constr := by simp

@[simp]
lemma ofAssignList_assign [DecidableEq Var] (ps : List (Var × Term Var Typ Fld)) (x : Var) :
    (ofAssignList ps).assign x = (ps.lookup x).getD {Atom.ofVar x} := by rfl

@[simp]
lemma ofAssignList_constr [DecidableEq Var] (ps : List (Var × Term Var Typ Fld))
    (κ : NonemptyAtom Var Typ Fld) :
    (ofAssignList ps).constr κ = ∅ := by rfl

/-- Drop all variable assignments from `σ`, retaining only its field constraints.
Used in the scope-safe repair of expression analysis (`let` and method calls). -/
def dropVars (σ : AbstractTransform Var Typ Fld) : AbstractTransform Var Typ Fld where
  assign x := {Atom.ofVar x}
  constr := σ.constr
  finite_assign := by simp
  finite_constr := σ.finite_constr

@[simp]
lemma dropVars_assign (σ : AbstractTransform Var Typ Fld) (x : Var) :
    σ.dropVars.assign x = {Atom.ofVar x} := by rfl

@[simp]
lemma dropVars_constr (σ : AbstractTransform Var Typ Fld) (κ : NonemptyAtom Var Typ Fld) :
    σ.dropVars.constr κ = σ.constr κ := by rfl

/-- Componentwise join `σ ∨ θ` of abstract transformations (Definition `def:join`,
`main.tex:969-972`). -/
def join [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (σ θ : AbstractTransform Var Typ Fld) : AbstractTransform Var Typ Fld where
  assign x := σ.assign x ∪ θ.assign x
  constr κ := σ.constr κ ∪ θ.constr κ
  finite_assign := by
    refine (σ.finite_assign.union θ.finite_assign).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    rw [hnot.1, hnot.2, Finset.union_idempotent] at hx
    exact hx rfl
  finite_constr := by
    refine (σ.finite_constr.union θ.finite_constr).subset ?_
    intro κ hκ
    simp only [Set.mem_ofPred_eq] at hκ
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    rw [hnot.1, hnot.2, Finset.empty_union] at hκ
    exact hκ rfl

@[simp]
lemma join_assign [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (σ θ : AbstractTransform Var Typ Fld) (x : Var) :
    (σ.join θ).assign x = σ.assign x ∪ θ.assign x := by rfl

@[simp]
lemma join_constr [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (σ θ : AbstractTransform Var Typ Fld) (κ : NonemptyAtom Var Typ Fld) :
    (σ.join θ).constr κ = σ.constr κ ∪ θ.constr κ := by rfl

/-- Commutativity of join of abstract transformations (`main.tex:680, 976`). -/
theorem join_comm [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (σ θ : AbstractTransform Var Typ Fld) :
    σ.join θ = θ.join σ := by
  ext x a
  · simp [Finset.union_comm]
  · simp [Finset.union_comm]

/-- Right identity of `⊥` for join of abstract transformations (`main.tex:680, 976`). -/
theorem join_bot [Finite Var] [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (σ : AbstractTransform Var Typ Fld) :
    σ.join bot = σ := by
  ext x a <;> simp

/-- Left identity of `⊥` for join of abstract transformations (`main.tex:976`). -/
theorem bot_join [Finite Var] [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (σ : AbstractTransform Var Typ Fld) :
    bot.join σ = σ := by
  rw [join_comm, join_bot]

/-- Pointwise partial order on abstract transformations. -/
instance instPartialOrder : PartialOrder (AbstractTransform Var Typ Fld) where
  le σ θ := (∀ x, σ.assign x ⊆ θ.assign x) ∧ (∀ κ, σ.constr κ ⊆ θ.constr κ)
  le_refl _ := ⟨fun _ ↦ Finset.Subset.refl _, fun _ ↦ Finset.Subset.refl _⟩
  le_trans _ _ _ h₁ h₂ :=
    ⟨fun x ↦ Finset.Subset.trans (h₁.1 x) (h₂.1 x),
     fun κ ↦ Finset.Subset.trans (h₁.2 κ) (h₂.2 κ)⟩
  le_antisymm _ _ h₁ h₂ :=
    AbstractTransform.ext
      (funext fun x ↦ Finset.Subset.antisymm (h₁.1 x) (h₂.1 x))
      (funext fun κ ↦ Finset.Subset.antisymm (h₁.2 κ) (h₂.2 κ))

/-- Characterization of the pointwise order on abstract transformations. -/
lemma le_iff {σ θ : AbstractTransform Var Typ Fld} :
    σ ≤ θ ↔ (∀ x, σ.assign x ⊆ θ.assign x) ∧ (∀ κ, σ.constr κ ⊆ θ.constr κ) := by rfl

instance instSemilatticeSup [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld] :
    SemilatticeSup (AbstractTransform Var Typ Fld) where
  sup := join
  le_sup_left σ θ := by
    rw [le_iff]
    exact ⟨fun _ ↦ Finset.subset_union_left, fun _ ↦ Finset.subset_union_left⟩
  le_sup_right σ θ := by
    rw [le_iff]
    exact ⟨fun _ ↦ Finset.subset_union_right, fun _ ↦ Finset.subset_union_right⟩
  sup_le σ θ δ h₁ h₂ := by
    rw [le_iff] at h₁ h₂ ⊢
    exact ⟨fun x ↦ Finset.union_subset (h₁.1 x) (h₂.1 x),
           fun κ ↦ Finset.union_subset (h₁.2 κ) (h₂.2 κ)⟩

/-- Supremum equals `join` on abstract transformations. -/
lemma sup_eq_join [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (σ θ : AbstractTransform Var Typ Fld) : σ ⊔ θ = σ.join θ := by rfl

/-- Monotonicity of `dropVars`. -/
lemma dropVars_mono {σ θ : AbstractTransform Var Typ Fld} (h : σ ≤ θ) :
    σ.dropVars ≤ θ.dropVars := by
  rw [le_iff] at h ⊢
  exact ⟨fun _ ↦ Finset.Subset.refl _, h.2⟩

/-- Finiteness of abstract transformations when `Var`, `Typ`, and `Fld` are finite. -/
instance instFinite [Finite Var] [Finite Typ] [Finite Fld] :
    Finite (AbstractTransform Var Typ Fld) := by
  classical
  have : Fintype Var := Fintype.ofFinite Var
  have : Fintype (Atom Var Typ Fld) := Fintype.ofFinite (Atom Var Typ Fld)
  have : Fintype (NonemptyAtom Var Typ Fld) := Fintype.ofFinite (NonemptyAtom Var Typ Fld)
  refine Finite.of_injective
    (fun σ : AbstractTransform Var Typ Fld ↦ (σ.assign, σ.constr)) ?_
  intro a b h
  exact AbstractTransform.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Complete lattice structure on abstract transformations over finite `Var`, `Typ`, `Fld`. -/
@[instance_reducible]
noncomputable def completeLatticeOfFinite [Finite Var] [Finite Typ] [Finite Fld]
    [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld] :
    CompleteLattice (AbstractTransform Var Typ Fld) := by
  classical
  have : Fintype (Atom Var Typ Fld) := Fintype.ofFinite (Atom Var Typ Fld)
  refine
    { (inferInstance : SemilatticeSup (AbstractTransform Var Typ Fld)) with
      inf := fun σ θ ↦
        ⟨fun x ↦ σ.assign x ∩ θ.assign x, fun κ ↦ σ.constr κ ∩ θ.constr κ,
          Set.toFinite _, Set.toFinite _⟩
      inf_le_left := fun σ θ ↦ by
        rw [le_iff]
        exact ⟨fun _ ↦ Finset.inter_subset_left, fun _ ↦ Finset.inter_subset_left⟩
      inf_le_right := fun σ θ ↦ by
        rw [le_iff]
        exact ⟨fun _ ↦ Finset.inter_subset_right, fun _ ↦ Finset.inter_subset_right⟩
      le_inf := fun δ σ θ h₁ h₂ ↦ by
        rw [le_iff] at h₁ h₂ ⊢
        exact ⟨fun x ↦ Finset.subset_inter (h₁.1 x) (h₂.1 x),
               fun κ ↦ Finset.subset_inter (h₁.2 κ) (h₂.2 κ)⟩
      top := ⟨fun _ ↦ Finset.univ, fun _ ↦ Finset.univ, Set.toFinite _, Set.toFinite _⟩
      le_top := fun σ ↦ by
        rw [le_iff]
        exact ⟨fun _ _ _ ↦ Finset.mem_univ _, fun _ _ _ ↦ Finset.mem_univ _⟩
      bot := bot
      bot_le := fun σ ↦ by
        rw [le_iff]
        exact ⟨fun _ ↦ Finset.empty_subset _, fun _ ↦ Finset.empty_subset _⟩
      sSup := fun S ↦
        ⟨fun x ↦ (Set.toFinite S).toFinset.biUnion (fun σ ↦ σ.assign x),
         fun κ ↦ (Set.toFinite S).toFinset.biUnion (fun σ ↦ σ.constr κ),
         Set.toFinite _, Set.toFinite _⟩
      isLUB_sSup := fun S ↦ by
        constructor
        · intro σ hσ
          rw [le_iff]
          exact ⟨fun x a ha ↦ Finset.mem_biUnion.mpr
              ⟨σ, (Set.Finite.mem_toFinset _).mpr hσ, ha⟩,
            fun κ a ha ↦ Finset.mem_biUnion.mpr
              ⟨σ, (Set.Finite.mem_toFinset _).mpr hσ, ha⟩⟩
        · intro u hu
          rw [le_iff]
          refine ⟨fun x a ha ↦ ?_, fun κ a ha ↦ ?_⟩
          · rcases Finset.mem_biUnion.mp ha with ⟨σ, hσ, haσ⟩
            have hle := hu ((Set.Finite.mem_toFinset _).mp hσ)
            rw [le_iff] at hle
            exact hle.1 x haσ
          · rcases Finset.mem_biUnion.mp ha with ⟨σ, hσ, haσ⟩
            have hle := hu ((Set.Finite.mem_toFinset _).mp hσ)
            rw [le_iff] at hle
            exact hle.2 κ haσ
      sInf := fun S ↦
        ⟨fun x ↦ Finset.univ.filter (fun a ↦ ∀ σ ∈ S, a ∈ σ.assign x),
         fun κ ↦ Finset.univ.filter (fun a ↦ ∀ σ ∈ S, a ∈ σ.constr κ),
         Set.toFinite _, Set.toFinite _⟩
      isGLB_sInf := fun S ↦ by
        constructor
        · intro σ hσ
          rw [le_iff]
          exact ⟨fun x a ha ↦ (Finset.mem_filter.mp ha).2 σ hσ,
                 fun κ a ha ↦ (Finset.mem_filter.mp ha).2 σ hσ⟩
        · intro l hl
          rw [le_iff]
          refine ⟨fun x a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun σ hσ ↦ ?_⟩,
            fun κ a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun σ hσ ↦ ?_⟩⟩
          · have hle := hl hσ
            rw [le_iff] at hle
            exact hle.1 x ha
          · have hle := hl hσ
            rw [le_iff] at hle
            exact hle.2 κ ha }

end AbstractTransform

end Papers.arxiv_2209_02147

end
