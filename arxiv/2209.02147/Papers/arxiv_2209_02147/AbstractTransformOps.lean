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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2209_02147.AbstractTransform

import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Data.Finset.Image
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.Iterate

/-!
# Operations on Abstract Transformations: Instantiation, Composition, and Join

This module formalizes Section 3.3 (`sec:trans:ops`, `main.tex:543-685`) and Appendix A
(`sec:trans:comp:join`, `main.tex:861-977`) of Ulrich Schöpp and Chuangjie Xu,
*Inferring Region Types via an Abstract Notion of Environment Transformation* (`arXiv:2209.02147`).

## Main definitions

- `Papers.arxiv_2209_02147.reachableFields`: reachable fields `R(A.h, E, env)`
  (`main.tex:553-563`), together with its iterative fixed-point characterization.
- `Papers.arxiv_2209_02147.evalAtom`, `Papers.arxiv_2209_02147.evalTerm`:
  instantiation `(b.G)[env]` and `u[env]` (Definition `def:inst:term`, `main.tex:583-598`).
- `Papers.arxiv_2209_02147.phiStep`, `Papers.arxiv_2209_02147.evalTransform`,
  `Papers.arxiv_2209_02147.iterEvalTransform`:
  instantiation of abstract transformations `σ(env)` (Definition `def:inst:trans`,
  `main.tex:624-641`) and finite-step iteration.
- `Papers.arxiv_2209_02147.substAtom`, `Papers.arxiv_2209_02147.substTerm`,
  `Papers.arxiv_2209_02147.substConstr`, `Papers.arxiv_2209_02147.AbstractTransform.comp`:
  substitution and composition `σθ` (Definitions `def:subst:term`, `def:subst:const`, `def:comp`,
  `main.tex:868-928`).

## Main results

- `Papers.arxiv_2209_02147.evalTransform_comp_le`,
  `Papers.arxiv_2209_02147.AbstractTransform.comp_empty_right`,
  `Papers.arxiv_2209_02147.AbstractTransform.comp_empty_left`:
  Theorem 1 (Composition of abstract transformations, `main.tex:670-673`).
- `Papers.arxiv_2209_02147.evalTransform_join_le`,
  `Papers.arxiv_2209_02147.AbstractTransform.join_comm`,
  `Papers.arxiv_2209_02147.AbstractTransform.join_bot`:
  Theorem 2 (Join of abstract transformations, `main.tex:679-682`).
- `Papers.arxiv_2209_02147.iterEvalTransform_eq_evalTransform`:
  finite-step convergence of the iterative algorithm in Definition `def:inst:trans`
  (reusing `CslibFrontier.Foundations.Order.FiniteFixedPoint`).
-/

public section

namespace Papers.arxiv_2209_02147

/-! ### Reachable Fields (`main.tex:553-563`) -/

section ReachableFields

variable {Typ Fld : Type*} (flds : Typ → Set Fld)

/-- One-step immediate-successor relation on `Typ × Fld` (`main.tex:559`):
`C.g ∈ S_{B.f}` iff `C ∈ env(B.f)`, `(f, g) ∈ E`, and `g ∈ Fld(C)`. -/
def immediateSuccRel (E : Finset (Fld × Fld)) (F : FieldEnv Typ Fld flds)
    (p q : Typ × Fld) : Prop :=
  q.1 ∈ F.lookup p.1 p.2 ∧ (p.2, q.2) ∈ E ∧ q.2 ∈ flds q.1

/-- Reachable fields `R(A.h, E, F)` from `A.h` via edge set `E` under field typing `F`
(`main.tex:553-563`), defined as reflexive-transitive closure of `immediateSuccRel`. -/
def reachableFields (A : Typ) (h : Fld) (E : Finset (Fld × Fld))
    (F : FieldEnv Typ Fld flds) : Set (Typ × Fld) :=
  { p | Relation.ReflTransGen (immediateSuccRel flds E F) (A, h) p }

/-- Monotone step operator for the iterative construction of `R(A.h, E, F)`
(`main.tex:555-561`). -/
def reachableStepHom (A : Typ) (h : Fld) (E : Finset (Fld × Fld))
    (F : FieldEnv Typ Fld flds) : Set (Typ × Fld) →o Set (Typ × Fld) where
  toFun S := insert (A, h) (S ∪ { q | ∃ p ∈ S, immediateSuccRel flds E F p q })
  monotone' S₁ S₂ hsub := by
    intro q hq
    rcases hq with rfl | hmem | ⟨p, hp, hstep⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hsub hmem))
    · exact Or.inr (Or.inr ⟨p, hsub hp, hstep⟩)

/-- The reflexive-transitive definition of `reachableFields` coincides with the least fixed point
of the iterative step operator in `main.tex:555-561`. -/
theorem reachableFields_eq_lfp (A : Typ) (h : Fld) (E : Finset (Fld × Fld))
    (F : FieldEnv Typ Fld flds) :
    reachableFields flds A h E F = (reachableStepHom flds A h E F).lfp := by
  apply Set.Subset.antisymm
  · intro p hp
    have hfix : reachableStepHom flds A h E F (reachableStepHom flds A h E F).lfp =
        (reachableStepHom flds A h E F).lfp := OrderHom.map_lfp _
    induction hp with
    | refl =>
      rw [← hfix]
      exact Or.inl rfl
    | tail _ hstep ih =>
      rw [← hfix]
      exact Or.inr (Or.inr ⟨_, ih, hstep⟩)
  · refine OrderHom.lfp_le _ ?_
    intro q hq
    rcases hq with rfl | hmem | ⟨p, hp, hstep⟩
    · exact Relation.ReflTransGen.refl
    · exact hmem
    · exact Relation.ReflTransGen.tail hp hstep

/-- Over finite `Typ` and `Fld`, iterating the reachable-fields step `|Typ × Fld|` times from `∅`
reaches `reachableFields` exactly (`main.tex:561`), via
`CslibFrontier.Foundations.Order.FiniteFixedPoint`. -/
theorem reachableFields_eq_iterate_card [Fintype Typ] [Fintype Fld]
    (A : Typ) (h : Fld) (E : Finset (Fld × Fld)) (F : FieldEnv Typ Fld flds) :
    reachableFields flds A h E F =
      ((reachableStepHom flds A h E F)^[Fintype.card (Typ × Fld)]) ∅ := by
  rw [reachableFields_eq_lfp]
  exact (OrderHom.iterate_card_bot_eq_lfp (reachableStepHom flds A h E F)).symm

/-- Every starting field `A.h` is reachable from itself. -/
lemma mem_reachableFields_self (A : Typ) (h : Fld) (E : Finset (Fld × Fld))
    (F : FieldEnv Typ Fld flds) :
    (A, h) ∈ reachableFields flds A h E F :=
  Relation.ReflTransGen.refl

/-- Monotonicity of `reachableFields` in edge set and field typing. -/
lemma reachableFields_mono {A : Typ} {h : Fld} {E₁ E₂ : Finset (Fld × Fld)}
    {F₁ F₂ : FieldEnv Typ Fld flds} (hE : E₁ ⊆ E₂) (hF : F₁ ≤ F₂) :
    reachableFields flds A h E₁ F₁ ⊆ reachableFields flds A h E₂ F₂ := by
  intro p hp
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih
      ⟨FieldEnv.lookup_mono hF _ _ hstep.1, hE hstep.2.1, hstep.2.2⟩

/-- With empty edge set, only the starting field `A.h` is reachable (`main.tex:571`). -/
lemma reachableFields_empty_edges (A : Typ) (h : Fld) (F : FieldEnv Typ Fld flds) :
    reachableFields flds A h ∅ F = {(A, h)} := by
  ext p
  constructor
  · intro hp
    cases hp with
    | refl => rfl
    | tail _ hstep => simp [immediateSuccRel] at hstep
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    subst hp
    exact Relation.ReflTransGen.refl

/-- Transitivity of field reachability. -/
lemma reachableFields_trans {A B C : Typ} {h f g : Fld} {E : Finset (Fld × Fld)}
    {F : FieldEnv Typ Fld flds}
    (h1 : (B, f) ∈ reachableFields flds A h E F)
    (h2 : (C, g) ∈ reachableFields flds B f E F) :
    (C, g) ∈ reachableFields flds A h E F :=
  Relation.ReflTransGen.trans h1 h2

/-- Extending a reachability path by one immediate successor step. -/
lemma reachableFields_step_mem {A B C : Typ} {h f g : Fld} {E : Finset (Fld × Fld)}
    {F : FieldEnv Typ Fld flds}
    (h1 : (B, f) ∈ reachableFields flds A h E F)
    (hC : C ∈ F.lookup B f) (hedge : (f, g) ∈ E) (hg : g ∈ flds C) :
    (C, g) ∈ reachableFields flds A h E F :=
  Relation.ReflTransGen.tail h1 ⟨hC, hedge, hg⟩

/-- If `(B, t) ∈ R(A.h, E, F)` and `t ∈ flds B`, then `h ∈ flds A`. -/
lemma head_mem_flds_of_reachable_and_flds {A B : Typ} {h t : Fld} {E : Finset (Fld × Fld)}
    {F : FieldEnv Typ Fld flds}
    (hreach : (B, t) ∈ reachableFields flds A h E F) (ht : t ∈ flds B) :
    h ∈ flds A := by
  rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨q, hstep, _⟩
  · cases hEq
    exact ht
  · exact FieldEnv.mem_flds_of_mem_lookup hstep.1

/-- Induction / upper-bound principle for `reachableFields`: any set containing `(A, h)` and
closed under one-step immediate successors contains `R(A.h, E, F)`. -/
lemma reachableFields_subset_of_closed {A : Typ} {h : Fld} {E : Finset (Fld × Fld)}
    {F : FieldEnv Typ Fld flds} {S : Set (Typ × Fld)}
    (hbase : (A, h) ∈ S)
    (hstep : ∀ B f C g, (B, f) ∈ S → C ∈ F.lookup B f → (f, g) ∈ E → g ∈ flds C → (C, g) ∈ S) :
    reachableFields flds A h E F ⊆ S := by
  intro p hp
  induction hp with
  | refl => exact hbase
  | @tail q r _ hr ih => exact hstep q.1 q.2 r.1 r.2 ih hr.1 hr.2.1 hr.2.2

end ReachableFields

/-! ### Instantiation of Atoms and Terms (`def:inst:term`, `main.tex:583-600`) -/

section EvalTerm

variable {Var Typ Fld : Type*} (flds : Typ → Set Fld)

/-- Instantiation `(A.G)[F]` of a type-based atom with respect to a field typing `F`
(`main.tex:588-589`). -/
def evalTypAtom (F : FieldEnv Typ Fld flds) (A : Typ) : FieldGraph Fld → Set Typ
  | .empty => {A}
  | .nonempty g => ⋃ B ∈ { B | (B, g.tail) ∈ reachableFields flds A g.head g.edges F },
      F.lookup B g.tail

/-- Instantiation `(b.G)[env]` of an atom `b.G` with respect to an environment `env`
(Definition `def:inst:term`, `main.tex:583-592`). -/
def evalAtom (env : Env Var Typ Fld flds) (α : Atom Var Typ Fld) : Set Typ :=
  match α.base with
  | .typ A => evalTypAtom flds env.fpart A α.graph
  | .var x => ⋃ A ∈ env.vpart x, evalTypAtom flds env.fpart A α.graph

/-- Instantiation `u[env]` of a term `u` with respect to an environment `env`
(`main.tex:593-597`). -/
def evalTerm (env : Env Var Typ Fld flds) (u : Term Var Typ Fld) : Set Typ :=
  ⋃ α ∈ u, evalAtom flds env α

@[simp]
lemma evalAtom_ofTyp (env : Env Var Typ Fld flds) (A : Typ) :
    evalAtom flds env (Atom.ofTyp A) = {A} := by
  simp [evalAtom, evalTypAtom]

@[simp]
lemma evalAtom_ofVar (env : Env Var Typ Fld flds) (x : Var) :
    evalAtom flds env (Atom.ofVar x) = env.vpart x := by
  ext A
  simp [evalAtom, evalTypAtom]

@[simp]
lemma evalAtom_mk_typ_empty (env : Env Var Typ Fld flds) (A : Typ) :
    evalAtom flds env ⟨.typ A, .empty⟩ = {A} := by
  simp [evalAtom, evalTypAtom]

@[simp]
lemma evalAtom_mk_var_empty (env : Env Var Typ Fld flds) (x : Var) :
    evalAtom flds env ⟨.var x, .empty⟩ = env.vpart x := by
  ext A
  simp [evalAtom, evalTypAtom]

@[simp]
lemma evalAtom_typField (env : Env Var Typ Fld flds) (A : Typ) (f : Fld) :
    evalAtom flds env (Atom.typField A f) = env.lookupField A f := by
  ext C
  simp [evalAtom, evalTypAtom, reachableFields_empty_edges]

@[simp]
lemma evalAtom_varField (env : Env Var Typ Fld flds) (x : Var) (f : Fld) :
    evalAtom flds env (Atom.varField x f) = ⋃ A ∈ env.vpart x, env.lookupField A f := by
  ext C
  simp [evalAtom, evalTypAtom, reachableFields_empty_edges]

@[simp]
lemma evalTypAtom_empty (F : FieldEnv Typ Fld flds) (A : Typ) :
    evalTypAtom flds F A .empty = {A} := by
  rfl

lemma evalTypAtom_nonempty (F : FieldEnv Typ Fld flds) (A : Typ) (g : NonemptyFieldGraph Fld) :
    evalTypAtom flds F A (.nonempty g) =
      ⋃ B ∈ { B | (B, g.tail) ∈ reachableFields flds A g.head g.edges F },
        F.lookup B g.tail := by
  rfl

lemma evalAtom_typ (env : Env Var Typ Fld flds) (A : Typ) (G : FieldGraph Fld) :
    evalAtom flds env ⟨.typ A, G⟩ = evalTypAtom flds env.fpart A G := by
  rfl

lemma evalAtom_var (env : Env Var Typ Fld flds) (x : Var) (G : FieldGraph Fld) :
    evalAtom flds env ⟨.var x, G⟩ =
      ⋃ A ∈ env.vpart x, evalTypAtom flds env.fpart A G := by
  rfl

@[simp]
lemma evalTerm_empty (env : Env Var Typ Fld flds) :
    evalTerm flds env ∅ = ∅ := by
  simp [evalTerm]

@[simp]
lemma evalTerm_singleton (env : Env Var Typ Fld flds) (α : Atom Var Typ Fld) :
    evalTerm flds env {α} = evalAtom flds env α := by
  simp [evalTerm]

/-- Term instantiation preserves term join. -/
lemma evalTerm_union [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (env : Env Var Typ Fld flds) (u v : Term Var Typ Fld) :
    evalTerm flds env (u ∪ v) = evalTerm flds env u ∪ evalTerm flds env v := by
  ext A
  simp only [evalTerm, Set.mem_iUnion, Set.mem_union, Finset.mem_union, exists_prop]
  constructor
  · rintro ⟨α, hα | hα, hmem⟩
    · exact Or.inl ⟨α, hα, hmem⟩
    · exact Or.inr ⟨α, hα, hmem⟩
  · rintro (⟨α, hα, hmem⟩ | ⟨α, hα, hmem⟩)
    · exact ⟨α, Or.inl hα, hmem⟩
    · exact ⟨α, Or.inr hα, hmem⟩

lemma evalTerm_insert [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    (env : Env Var Typ Fld flds) (α : Atom Var Typ Fld) (u : Term Var Typ Fld) :
    evalTerm flds env (insert α u) = evalAtom flds env α ∪ evalTerm flds env u := by
  rw [← Finset.singleton_union, evalTerm_union, evalTerm_singleton]

/-- Term instantiation preserves indexed finite unions of terms. -/
lemma evalTerm_biUnion [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]
    {ι : Type*} (env : Env Var Typ Fld flds) (s : Finset ι) (f : ι → Term Var Typ Fld) :
    evalTerm flds env (s.biUnion f) = ⋃ i ∈ s, evalTerm flds env (f i) := by
  ext A
  simp only [evalTerm, Set.mem_iUnion, Finset.mem_biUnion, exists_prop]
  constructor
  · rintro ⟨α, ⟨i, hi, hα⟩, hmem⟩
    exact ⟨i, hi, α, hα, hmem⟩
  · rintro ⟨i, hi, α, hα, hmem⟩
    exact ⟨α, ⟨i, hi, hα⟩, hmem⟩

/-- Monotonicity of `evalTypAtom` in the field typing. -/
lemma evalTypAtom_mono {F₁ F₂ : FieldEnv Typ Fld flds} (hF : F₁ ≤ F₂)
    (A : Typ) (G : FieldGraph Fld) :
    evalTypAtom flds F₁ A G ⊆ evalTypAtom flds F₂ A G := by
  cases G with
  | empty => exact Set.Subset.rfl
  | nonempty g =>
    intro C hC
    simp only [evalTypAtom, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hC ⊢
    rcases hC with ⟨B, hreach, hmem⟩
    exact ⟨B, reachableFields_mono flds Finset.Subset.rfl hF hreach,
      FieldEnv.lookup_mono hF _ _ hmem⟩

/-- Monotonicity of `evalAtom` in the environment. -/
lemma evalAtom_mono {env₁ env₂ : Env Var Typ Fld flds} (h : env₁ ≤ env₂)
    (α : Atom Var Typ Fld) :
    evalAtom flds env₁ α ⊆ evalAtom flds env₂ α := by
  cases hbase : α.base with
  | typ A =>
    simp only [evalAtom, hbase]
    exact evalTypAtom_mono flds h.2 A α.graph
  | var x =>
    simp only [evalAtom, hbase]
    intro C hC
    simp only [Set.mem_iUnion, exists_prop] at hC ⊢
    rcases hC with ⟨A, hA, hmem⟩
    exact ⟨A, h.1 x hA, evalTypAtom_mono flds h.2 A α.graph hmem⟩

/-- Monotonicity of `evalTerm` in both environment and term. -/
lemma evalTerm_mono {env₁ env₂ : Env Var Typ Fld flds} {u₁ u₂ : Term Var Typ Fld}
    (henv : env₁ ≤ env₂) (hu : u₁ ⊆ u₂) :
    evalTerm flds env₁ u₁ ⊆ evalTerm flds env₂ u₂ := by
  intro C hC
  simp only [evalTerm, Set.mem_iUnion, exists_prop] at hC ⊢
  rcases hC with ⟨α, hα, hmem⟩
  exact ⟨α, hu hα, evalAtom_mono flds henv α hmem⟩

/-- Key reachability concatenation lemma: if `C ∈ evalTypAtom flds F A G₁` and
`(D, t) ∈ R(C.h₂, E₂, F)` with `t ∈ flds D`, then `(D, t)` is reachable from `A` via
`G₁.⟨h₂, E₂, t⟩`. -/
lemma reachable_concat_of_mem_evalTypAtom [DecidableEq Fld]
    {F : FieldEnv Typ Fld flds} {A C D : Typ} {G₁ : FieldGraph Fld}
    {g₂ : NonemptyFieldGraph Fld}
    (hC : C ∈ evalTypAtom flds F A G₁)
    (hD : (D, g₂.tail) ∈ reachableFields flds C g₂.head g₂.edges F)
    (hfld : g₂.tail ∈ flds D) :
    (D, (G₁.concatNonempty g₂).tail) ∈
      reachableFields flds A (G₁.concatNonempty g₂).head (G₁.concatNonempty g₂).edges F := by
  cases G₁ with
  | empty =>
    simp only [evalTypAtom, Set.mem_singleton_iff] at hC
    subst hC
    simpa using hD
  | nonempty g₁ =>
    simp only [evalTypAtom, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hC
    rcases hC with ⟨B₁, hreach1, hCmem⟩
    have hhead : g₂.head ∈ flds C :=
      head_mem_flds_of_reachable_and_flds flds hD hfld
    set E := insert (g₁.tail, g₂.head) (g₁.edges ∪ g₂.edges)
    have hsub1 : g₁.edges ⊆ E := fun e he ↦ Finset.mem_insert_of_mem (Finset.mem_union_left _ he)
    have hsub2 : g₂.edges ⊆ E := fun e he ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ he)
    have hr1 : (B₁, g₁.tail) ∈ reachableFields flds A g₁.head E F :=
      reachableFields_mono flds hsub1 le_rfl hreach1
    have hrMid : (C, g₂.head) ∈ reachableFields flds A g₁.head E F :=
      reachableFields_step_mem flds hr1 hCmem (Finset.mem_insert_self _ _) hhead
    have hr2 : (D, g₂.tail) ∈ reachableFields flds C g₂.head E F :=
      reachableFields_mono flds hsub2 le_rfl hD
    simpa using reachableFields_trans flds hrMid hr2

/-- Key atom concatenation lemma: if `C ∈ evalTypAtom flds F A G₁` and
`D ∈ evalTypAtom flds F C G₂`, then `D ∈ evalTypAtom flds F A (G₁.concat G₂)`. -/
lemma evalTypAtom_concat_mem [DecidableEq Fld]
    {F : FieldEnv Typ Fld flds} {A C D : Typ} {G₁ G₂ : FieldGraph Fld}
    (hC : C ∈ evalTypAtom flds F A G₁) (hD : D ∈ evalTypAtom flds F C G₂) :
    D ∈ evalTypAtom flds F A (G₁.concat G₂) := by
  cases G₂ with
  | empty =>
    simp only [evalTypAtom, Set.mem_singleton_iff] at hD
    subst hD
    simpa using hC
  | nonempty g₂ =>
    simp only [evalTypAtom, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hD
    rcases hD with ⟨B₂, hreach2, hDmem⟩
    have hfld : g₂.tail ∈ flds B₂ := FieldEnv.mem_flds_of_mem_lookup hDmem
    have hreach := reachable_concat_of_mem_evalTypAtom flds hC hreach2 hfld
    rw [← FieldGraph.nonempty_concatNonempty]
    simp only [evalTypAtom, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    have htail : (G₁.concatNonempty g₂).tail = g₂.tail := FieldGraph.concatNonempty_tail G₁ g₂
    exact ⟨B₂, htail ▸ hreach, htail.symm ▸ hDmem⟩

/-- Atom-level concatenation soundness: if `C ∈ evalAtom flds env α` and
`D ∈ evalTypAtom flds env.fpart C G`, then `D ∈ evalAtom flds env (α.concat G)`. -/
lemma evalAtom_concat_mem [DecidableEq Fld]
    {env : Env Var Typ Fld flds} {α : Atom Var Typ Fld} {G : FieldGraph Fld} {C D : Typ}
    (hC : C ∈ evalAtom flds env α) (hD : D ∈ evalTypAtom flds env.fpart C G) :
    D ∈ evalAtom flds env (α.concat G) := by
  cases α with
  | mk b G₁ =>
    cases b with
    | typ A =>
      simpa [evalAtom] using evalTypAtom_concat_mem flds hC hD
    | var x =>
      simp only [evalAtom, Atom.concat_base, Atom.concat_graph, Set.mem_iUnion,
        exists_prop] at hC ⊢
      rcases hC with ⟨A, hA, hCA⟩
      exact ⟨A, hA, evalTypAtom_concat_mem flds hCA hD⟩

end EvalTerm

/-! ### Instantiation of Abstract Transformations (`def:inst:trans`, `main.tex:624-641`) -/

section EvalTransform

variable {Var Typ Fld : Type*} (flds : Typ → Set Fld)

/-- Field-typing update component of `φ_σ(V, F)` (`main.tex:630-631`). -/
def phiStepField (σ : AbstractTransform Var Typ Fld) (V : Var → Set Typ)
    (F : FieldEnv Typ Fld flds) : FieldEnv Typ Fld flds where
  val A f hf :=
    F.val A f hf ∪
      ⋃ (κ : NonemptyAtom Var Typ Fld) (_ : κ.graph.tail = f)
        (_ : ∃ B ∈ evalAtom flds ⟨V, F⟩ ⟨κ.base, .empty⟩,
          (A, f) ∈ reachableFields flds B κ.graph.head κ.graph.edges F),
        evalTerm flds ⟨V, F⟩ (σ.constr κ)

/-- Endofunction `φ_σ` on environments (Definition `def:inst:trans`, `main.tex:626-633`). -/
def phiStep (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    Env Var Typ Fld flds where
  vpart x := evalTerm flds env (σ.assign x)
  fpart := phiStepField flds σ env.vpart env.fpart

lemma phiStep_vpart (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) (x : Var) :
    (phiStep flds σ env).vpart x = evalTerm flds env (σ.assign x) := by
  rfl

lemma phiStep_fpart (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    (phiStep flds σ env).fpart = phiStepField flds σ env.vpart env.fpart := by
  rfl

lemma mem_phiStepField_iff (σ : AbstractTransform Var Typ Fld) (V : Var → Set Typ)
    (F : FieldEnv Typ Fld flds) (A : Typ) (f : Fld) (hf : f ∈ flds A) (C : Typ) :
    C ∈ (phiStepField flds σ V F).val A f hf ↔
      C ∈ F.val A f hf ∨
        ∃ κ : NonemptyAtom Var Typ Fld,
          κ.graph.tail = f ∧
          (∃ B ∈ evalAtom flds ⟨V, F⟩ ⟨κ.base, .empty⟩,
            (A, f) ∈ reachableFields flds B κ.graph.head κ.graph.edges F) ∧
          C ∈ evalTerm flds ⟨V, F⟩ (σ.constr κ) := by
  simp only [phiStepField, Set.mem_union, Set.mem_iUnion, exists_prop]

/-- Monotonicity of `phiStepField` in transformation, variable typing, and field typing. -/
lemma phiStepField_mono {σ₁ σ₂ : AbstractTransform Var Typ Fld}
    {V₁ V₂ : Var → Set Typ} {F₁ F₂ : FieldEnv Typ Fld flds}
    (hσ : σ₁ ≤ σ₂) (hV : ∀ x, V₁ x ⊆ V₂ x) (hF : F₁ ≤ F₂) :
    phiStepField flds σ₁ V₁ F₁ ≤ phiStepField flds σ₂ V₂ F₂ := by
  intro A f hf C hC
  rcases hC with hC | hC
  · exact Or.inl (hF A f hf hC)
  · right
    simp only [Set.mem_iUnion, exists_prop] at hC ⊢
    rcases hC with ⟨κ, htail, ⟨B, hB, hreach⟩, hmem⟩
    have henv : (⟨V₁, F₁⟩ : Env Var Typ Fld flds) ≤ ⟨V₂, F₂⟩ := ⟨hV, hF⟩
    refine ⟨κ, htail, ⟨B, evalAtom_mono flds henv _ hB,
      reachableFields_mono flds Finset.Subset.rfl hF hreach⟩,
      evalTerm_mono flds henv (hσ.2 κ) hmem⟩

/-- Monotone field-typing operator `F' ↦ F₀ ⊔ (φ_σ(V₀, F'))|_f` whose least fixed point is the
field component of `σ(V₀, F₀)`. -/
def fieldUpdateHom (σ : AbstractTransform Var Typ Fld) (V₀ : Var → Set Typ)
    (F₀ : FieldEnv Typ Fld flds) : FieldEnv Typ Fld flds →o FieldEnv Typ Fld flds where
  toFun F := F₀ ⊔ phiStepField flds σ V₀ F
  monotone' _ _ hF :=
    sup_le_sup_left (phiStepField_mono flds le_rfl (fun _ ↦ Set.Subset.rfl) hF) F₀

/-- Field component of the instantiated environment `σ(env)` (`main.tex:634-640`), defined as
the least fixed point of `fieldUpdateHom`. -/
def evalTransformField (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    FieldEnv Typ Fld flds :=
  (fieldUpdateHom flds σ env.vpart env.fpart).lfp

/-- Instantiation `σ(env)` of an abstract transformation `σ` at environment `env`
(Definition `def:inst:trans`, `main.tex:624-641`). -/
def evalTransform (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    Env Var Typ Fld flds :=
  phiStep flds σ ⟨env.vpart, evalTransformField flds σ env⟩

/-- The input field typing is bounded by the instantiated field typing. -/
lemma le_evalTransformField (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    env.fpart ≤ evalTransformField flds σ env := by
  have hfix : fieldUpdateHom flds σ env.vpart env.fpart (evalTransformField flds σ env) =
      evalTransformField flds σ env := OrderHom.map_lfp _
  rw [← hfix]
  exact le_sup_left

/-- The instantiated field typing is closed under `phiStepField`. -/
lemma phiStepField_evalTransformField_le (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) :
    phiStepField flds σ env.vpart (evalTransformField flds σ env) ≤
      evalTransformField flds σ env := by
  have hfix : fieldUpdateHom flds σ env.vpart env.fpart (evalTransformField flds σ env) =
      evalTransformField flds σ env := OrderHom.map_lfp _
  calc
    phiStepField flds σ env.vpart (evalTransformField flds σ env)
        ≤ env.fpart ⊔ phiStepField flds σ env.vpart (evalTransformField flds σ env) :=
      le_sup_right
    _ = evalTransformField flds σ env := hfix

/-- `phiStepField` is inflationary (weak update). -/
lemma self_le_phiStepField (σ : AbstractTransform Var Typ Fld) (V : Var → Set Typ)
    (F : FieldEnv Typ Fld flds) :
    F ≤ phiStepField flds σ V F :=
  fun _ _ _ _ h ↦ Or.inl h

/-- The instantiated field typing is a fixed point of `phiStepField`. -/
lemma phiStepField_evalTransformField_eq (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) :
    phiStepField flds σ env.vpart (evalTransformField flds σ env) =
      evalTransformField flds σ env :=
  le_antisymm (phiStepField_evalTransformField_le flds σ env)
    (self_le_phiStepField flds σ env.vpart (evalTransformField flds σ env))

/-- The field component of `σ(env)` equals `evalTransformField flds σ env`. -/
theorem evalTransform_fpart (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    (evalTransform flds σ env).fpart = evalTransformField flds σ env :=
  phiStepField_evalTransformField_eq flds σ env

/-- The variable component of `σ(env)` evaluates each `σ(x)` at `(env|_v, (σ(env))|_f)`. -/
theorem evalTransform_vpart (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds)
    (x : Var) :
    (evalTransform flds σ env).vpart x =
      evalTerm flds ⟨env.vpart, (evalTransform flds σ env).fpart⟩ (σ.assign x) := by
  rw [evalTransform_fpart]
  rfl

/-- Fixed-point property of `evalTransform`: applying `φ_σ` once more to `(env|_v, σ(env)|_f)`
leaves `σ(env)` unchanged (`main.tex:637-638`). -/
theorem evalTransform_fixedPt (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    phiStep flds σ ⟨env.vpart, (evalTransform flds σ env).fpart⟩ =
      evalTransform flds σ env := by
  rw [evalTransform_fpart]
  rfl

/-- Leastness principle for the field component of `σ(env)`. -/
theorem evalTransform_fpart_le {σ : AbstractTransform Var Typ Fld} {env : Env Var Typ Fld flds}
    {F : FieldEnv Typ Fld flds}
    (hinit : env.fpart ≤ F) (hstep : phiStepField flds σ env.vpart F ≤ F) :
    (evalTransform flds σ env).fpart ≤ F := by
  rw [evalTransform_fpart]
  exact OrderHom.lfp_le _ (sup_le hinit hstep)

/-- Field-typing component of `evalTransform` satisfies every constraint of `σ`. -/
lemma evalTransform_fpart_constr_subset (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) (κ : NonemptyAtom Var Typ Fld)
    {A B : Typ} {f : Fld} (hf : f ∈ flds A) (htail : κ.graph.tail = f)
    (hB : B ∈ evalAtom flds ⟨env.vpart, (evalTransform flds σ env).fpart⟩
      ⟨κ.base, .empty⟩)
    (hreach : (A, f) ∈ reachableFields flds B κ.graph.head κ.graph.edges
      (evalTransform flds σ env).fpart) :
    evalTerm flds ⟨env.vpart, (evalTransform flds σ env).fpart⟩ (σ.constr κ) ⊆
      (evalTransform flds σ env).fpart.val A f hf := by
  intro C hC
  have hle := phiStepField_evalTransformField_le flds σ env
  rw [← evalTransform_fpart flds σ env] at hle
  apply hle A f hf
  right
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨κ, htail, ⟨B, hB, hreach⟩, hC⟩

/-- Every starting environment field typing is bounded by the instantiated field typing. -/
theorem env_fpart_le_evalTransform_fpart (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) :
    env.fpart ≤ (evalTransform flds σ env).fpart := by
  rw [evalTransform_fpart]
  exact le_evalTransformField flds σ env

/-- A constraint-free abstract transformation preserves the field typing of any environment. -/
theorem evalTransform_fpart_eq_of_constr_empty {σ : AbstractTransform Var Typ Fld}
    (hσ : ∀ κ, σ.constr κ = ∅) (env : Env Var Typ Fld flds) :
    (evalTransform flds σ env).fpart = env.fpart := by
  apply le_antisymm
  · refine evalTransform_fpart_le flds le_rfl ?_
    intro A f hf C hC
    rcases hC with hC | hC
    · exact hC
    · simp [hσ] at hC
  · exact env_fpart_le_evalTransform_fpart flds σ env

/-- The empty transformation `[]` instantiates to the identity function on environments
(`main.tex:525, 647`). -/
theorem evalTransform_empty (env : Env Var Typ Fld flds) :
    evalTransform flds AbstractTransform.empty env = env := by
  have hf := evalTransform_fpart_eq_of_constr_empty flds
    (σ := AbstractTransform.empty) (fun _ ↦ by simp) env
  ext x C
  · rw [evalTransform_vpart, hf]
    simp
  · rw [hf]

/-- Dropping variable assignments leaves the field component of `σ(env)` unchanged. -/
theorem evalTransform_dropVars_fpart (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) :
    (evalTransform flds σ.dropVars env).fpart = (evalTransform flds σ env).fpart := by
  have hphi : ∀ F, phiStepField flds σ.dropVars env.vpart F = phiStepField flds σ env.vpart F := by
    intro F
    ext A f hf C
    simp [phiStepField]
  have hhom : fieldUpdateHom flds σ.dropVars env.vpart env.fpart =
      fieldUpdateHom flds σ env.vpart env.fpart := by
    ext F A f hf C
    change C ∈ (env.fpart ⊔ phiStepField flds σ.dropVars env.vpart F).val A f hf ↔
      C ∈ (env.fpart ⊔ phiStepField flds σ env.vpart F).val A f hf
    rw [hphi]
  simp [evalTransform_fpart, evalTransformField, hhom]

/-- Dropping variable assignments preserves the variable typing of `env`. -/
theorem evalTransform_dropVars_vpart (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) (x : Var) :
    (evalTransform flds σ.dropVars env).vpart x = env.vpart x := by
  rw [evalTransform_vpart]
  simp

/-- Monotonicity of `evalTransform` in both the abstract transformation and the environment. -/
theorem evalTransform_mono {σ₁ σ₂ : AbstractTransform Var Typ Fld}
    {env₁ env₂ : Env Var Typ Fld flds} (hσ : σ₁ ≤ σ₂) (henv : env₁ ≤ env₂) :
    evalTransform flds σ₁ env₁ ≤ evalTransform flds σ₂ env₂ := by
  have hf : (evalTransform flds σ₁ env₁).fpart ≤ (evalTransform flds σ₂ env₂).fpart := by
    refine evalTransform_fpart_le flds ?_ ?_
    · rw [evalTransform_fpart]
      exact le_trans henv.2 (le_evalTransformField flds σ₂ env₂)
    · calc
        phiStepField flds σ₁ env₁.vpart (evalTransform flds σ₂ env₂).fpart
            ≤ phiStepField flds σ₂ env₂.vpart (evalTransform flds σ₂ env₂).fpart :=
          phiStepField_mono flds hσ henv.1 le_rfl
        _ ≤ (evalTransform flds σ₂ env₂).fpart := by
          rw [evalTransform_fpart]
          exact phiStepField_evalTransformField_le flds σ₂ env₂
  refine ⟨fun x ↦ ?_, hf⟩
  rw [evalTransform_vpart, evalTransform_vpart]
  exact evalTerm_mono flds ⟨henv.1, hf⟩ (hσ.1 x)

/-- Exact iterative sequence of environments in Definition `def:inst:trans` (`main.tex:634-640`):
`iter 0 = env`, `iter (n + 1) = φ_σ(env|_v, (iter n)|_f)`. -/
def iterEvalTransform (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    ℕ → Env Var Typ Fld flds
  | 0 => env
  | n + 1 => phiStep flds σ ⟨env.vpart, (iterEvalTransform σ env n).fpart⟩

private lemma env_fpart_le_iterEvalTransform_fpart (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) :
    ∀ n : ℕ, env.fpart ≤ (iterEvalTransform flds σ env n).fpart
  | 0 => le_rfl
  | n + 1 =>
    le_trans (env_fpart_le_iterEvalTransform_fpart σ env n)
      (self_le_phiStepField flds σ env.vpart _)

private lemma iterate_bot_le_iterEvalTransform_fpart (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) :
    ∀ n : ℕ, ((fieldUpdateHom flds σ env.vpart env.fpart)^[n]) ⊥ ≤
      (iterEvalTransform flds σ env n).fpart
  | 0 => bot_le
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    refine sup_le (env_fpart_le_iterEvalTransform_fpart flds σ env (n + 1)) ?_
    exact phiStepField_mono flds le_rfl (fun _ ↦ Set.Subset.rfl)
      (iterate_bot_le_iterEvalTransform_fpart σ env n)

private lemma iterEvalTransform_fpart_le_evalTransformField (σ : AbstractTransform Var Typ Fld)
    (env : Env Var Typ Fld flds) :
    ∀ n : ℕ, (iterEvalTransform flds σ env n).fpart ≤ evalTransformField flds σ env
  | 0 => le_evalTransformField flds σ env
  | n + 1 => by
    calc
      phiStepField flds σ env.vpart (iterEvalTransform flds σ env n).fpart
          ≤ phiStepField flds σ env.vpart (evalTransformField flds σ env) :=
        phiStepField_mono flds le_rfl (fun _ ↦ Set.Subset.rfl)
          (iterEvalTransform_fpart_le_evalTransformField σ env n)
      _ ≤ evalTransformField flds σ env := phiStepField_evalTransformField_le flds σ env

private def fieldEnvToSet (F : FieldEnv Typ Fld flds) : Set (Typ × Fld × Typ) :=
  { t | t.2.2 ∈ F.lookup t.1 t.2.1 }

private def setToFieldEnv (S : Set (Typ × Fld × Typ)) : FieldEnv Typ Fld flds where
  val A f _ := { C | (A, f, C) ∈ S }

private lemma setToFieldEnv_fieldEnvToSet (F : FieldEnv Typ Fld flds) :
    setToFieldEnv flds (fieldEnvToSet flds F) = F := by
  ext A f hf C
  simp [setToFieldEnv, fieldEnvToSet, FieldEnv.lookup_of_mem _ hf]

private lemma fieldEnvToSet_mono {F₁ F₂ : FieldEnv Typ Fld flds} (h : F₁ ≤ F₂) :
    fieldEnvToSet flds F₁ ⊆ fieldEnvToSet flds F₂ := by
  rintro ⟨A, f, C⟩ hmem
  exact FieldEnv.lookup_mono h A f hmem

private lemma setToFieldEnv_mono {S₁ S₂ : Set (Typ × Fld × Typ)} (h : S₁ ⊆ S₂) :
    setToFieldEnv flds S₁ ≤ setToFieldEnv flds S₂ :=
  fun _ _ _ _ hC ↦ h hC

private def setFieldUpdateHom (σ : AbstractTransform Var Typ Fld) (V₀ : Var → Set Typ)
    (F₀ : FieldEnv Typ Fld flds) : Set (Typ × Fld × Typ) →o Set (Typ × Fld × Typ) where
  toFun S := fieldEnvToSet flds (fieldUpdateHom flds σ V₀ F₀ (setToFieldEnv flds S))
  monotone' _ _ h :=
    fieldEnvToSet_mono flds ((fieldUpdateHom flds σ V₀ F₀).monotone (setToFieldEnv_mono flds h))

private lemma iterate_setFieldUpdateHom_eq (σ : AbstractTransform Var Typ Fld)
    (V₀ : Var → Set Typ) (F₀ : FieldEnv Typ Fld flds) :
    ∀ n : ℕ, setToFieldEnv flds (((setFieldUpdateHom flds σ V₀ F₀)^[n]) ∅) =
      ((fieldUpdateHom flds σ V₀ F₀)^[n]) ⊥
  | 0 => by
    ext A f hf C
    simp [setToFieldEnv]
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change setToFieldEnv flds
      (fieldEnvToSet flds
        (fieldUpdateHom flds σ V₀ F₀
          (setToFieldEnv flds (((setFieldUpdateHom flds σ V₀ F₀)^[n]) ∅)))) = _
    rw [setToFieldEnv_fieldEnvToSet, iterate_setFieldUpdateHom_eq σ V₀ F₀ n]

/-- Finite-step convergence of Definition `def:inst:trans` (`main.tex:634-640`): over finite
`Typ` and `Fld`, after `N = |Typ × Fld × Typ| + 1` iterations the iterative procedure reaches the
exact fixed point `evalTransform flds σ env` (via
`CslibFrontier.Foundations.Order.FiniteFixedPoint`). -/
theorem iterEvalTransform_eq_evalTransform [Fintype Typ] [Fintype Fld]
    (σ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    iterEvalTransform flds σ env (Fintype.card (Typ × Fld × Typ) + 1) =
      evalTransform flds σ env := by
  set N := Fintype.card (Typ × Fld × Typ)
  have hf_eq : (iterEvalTransform flds σ env N).fpart = evalTransformField flds σ env := by
    apply le_antisymm (iterEvalTransform_fpart_le_evalTransformField flds σ env N)
    have hcard : ((setFieldUpdateHom flds σ env.vpart env.fpart)^[N]) ∅ =
        (setFieldUpdateHom flds σ env.vpart env.fpart).lfp :=
      OrderHom.iterate_card_bot_eq_lfp (setFieldUpdateHom flds σ env.vpart env.fpart)
    have hfp : fieldUpdateHom flds σ env.vpart env.fpart
        (((fieldUpdateHom flds σ env.vpart env.fpart)^[N]) ⊥) =
        ((fieldUpdateHom flds σ env.vpart env.fpart)^[N]) ⊥ := by
      have hfixS := OrderHom.map_lfp (setFieldUpdateHom flds σ env.vpart env.fpart)
      rw [← hcard] at hfixS
      have := congrArg (setToFieldEnv flds) hfixS
      rw [iterate_setFieldUpdateHom_eq] at this
      change setToFieldEnv flds
        (fieldEnvToSet flds
          (fieldUpdateHom flds σ env.vpart env.fpart
            (setToFieldEnv flds (((setFieldUpdateHom flds σ env.vpart env.fpart)^[N]) ∅)))) = _
        at this
      rw [setToFieldEnv_fieldEnvToSet, iterate_setFieldUpdateHom_eq] at this
      exact this
    exact le_trans (OrderHom.lfp_le _ hfp.le)
      (iterate_bot_le_iterEvalTransform_fpart flds σ env N)
  simp [iterEvalTransform, hf_eq, evalTransform]

end EvalTransform

/-! ### Substitution and Composition (Appendix A, `main.tex:868-928`) -/

section Composition

variable {Var Typ Fld : Type*} [DecidableEq Var] [DecidableEq Typ] [DecidableEq Fld]

/-- Substitution `(b.G)θ` of an atom according to an abstract transformation `θ`
(Definition `def:subst:term`, `main.tex:868-879`). -/
def substAtom (θ : AbstractTransform Var Typ Fld) (α : Atom Var Typ Fld) :
    Term Var Typ Fld :=
  match α.base with
  | .typ A => {⟨.typ A, α.graph⟩}
  | .var x => Term.concat (θ.assign x) α.graph

/-- Substitution `uθ` of a term according to an abstract transformation `θ`
(`main.tex:880-883`). -/
def substTerm (θ : AbstractTransform Var Typ Fld) (u : Term Var Typ Fld) :
    Term Var Typ Fld :=
  u.biUnion (substAtom θ)

/-- Substituted constraint keys `κθ` for a nonempty access graph `κ = b.g`. -/
def substConstrKeys (θ : AbstractTransform Var Typ Fld) (κ : NonemptyAtom Var Typ Fld) :
    Finset (NonemptyAtom Var Typ Fld) :=
  match κ.base with
  | .typ A => {⟨.typ A, κ.graph⟩}
  | .var x => Term.concatNonempty (θ.assign x) κ.graph

/-- Substitution `(κ :≥ u)θ` of a constraint according to an abstract transformation `θ`
(Definition `def:subst:const`, `main.tex:890-896`). -/
def substConstr (θ : AbstractTransform Var Typ Fld) (κ : NonemptyAtom Var Typ Fld)
    (u : Term Var Typ Fld) : Finset (NonemptyAtom Var Typ Fld × Term Var Typ Fld) :=
  (substConstrKeys θ κ).image (fun α ↦ (α, substTerm θ u))

lemma substAtom_typ (θ : AbstractTransform Var Typ Fld) (A : Typ) (G : FieldGraph Fld) :
    substAtom θ ⟨.typ A, G⟩ = {⟨.typ A, G⟩} := by
  rfl

lemma substAtom_var (θ : AbstractTransform Var Typ Fld) (x : Var) (G : FieldGraph Fld) :
    substAtom θ ⟨.var x, G⟩ = Term.concat (θ.assign x) G := by
  rfl

lemma substConstrKeys_typ (θ : AbstractTransform Var Typ Fld) (A : Typ)
    (g : NonemptyFieldGraph Fld) :
    substConstrKeys θ ⟨.typ A, g⟩ = {⟨.typ A, g⟩} := by
  rfl

lemma substConstrKeys_var (θ : AbstractTransform Var Typ Fld) (x : Var)
    (g : NonemptyFieldGraph Fld) :
    substConstrKeys θ ⟨.var x, g⟩ = Term.concatNonempty (θ.assign x) g := by
  rfl

lemma substConstrKeys_varField (θ : AbstractTransform Var Typ Fld) (x : Var) (f : Fld) :
    substConstrKeys θ (NonemptyAtom.varField x f) =
      Term.concatNonempty (θ.assign x) (NonemptyFieldGraph.single f) := by
  simp [substConstrKeys]

lemma substConstrKeys_typField (θ : AbstractTransform Var Typ Fld) (A : Typ) (f : Fld) :
    substConstrKeys θ (NonemptyAtom.typField A f) = {NonemptyAtom.typField A f} := by
  simp only [substConstrKeys, NonemptyAtom.typField_base, NonemptyAtom.typField_graph]
  ext κ
  simp only [Finset.mem_singleton]
  constructor <;> intro h <;> subst h <;> ext <;> simp

lemma substTerm_insert (θ : AbstractTransform Var Typ Fld) (α : Atom Var Typ Fld)
    (u : Term Var Typ Fld) :
    substTerm θ (insert α u) = substAtom θ α ∪ substTerm θ u := by
  simp [substTerm]

@[simp]
lemma substAtom_empty (α : Atom Var Typ Fld) :
    substAtom AbstractTransform.empty α = {α} := by
  cases α with
  | mk b G =>
    cases b with
    | typ A => rfl
    | var x =>
      ext β
      simp only [substAtom, AbstractTransform.empty_assign, Term.singleton_concat,
        Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp

/-- Substituting with any transformation whose variable assignments are all identities leaves every
term unchanged. -/
theorem substTerm_eq_self_of_assign_id {θ : AbstractTransform Var Typ Fld}
    (hθ : ∀ x, θ.assign x = {Atom.ofVar x}) (u : Term Var Typ Fld) :
    substTerm θ u = u := by
  ext α
  simp only [substTerm, Finset.mem_biUnion]
  constructor
  · rintro ⟨β, hβ, hα⟩
    cases β with
    | mk b G =>
      cases b with
      | typ A =>
        simp only [substAtom, Finset.mem_singleton] at hα
        subst hα
        exact hβ
      | var v =>
        simp only [substAtom, hθ, Term.singleton_concat, Finset.mem_singleton] at hα
        subst hα
        have hEqβ : (Atom.ofVar (Typ := Typ) v).concat G = ⟨.var v, G⟩ := by
          ext <;> simp
        rw [hEqβ]
        exact hβ
  · intro hα
    refine ⟨α, hα, ?_⟩
    cases α with
    | mk b G =>
      cases b with
      | typ A => simp [substAtom]
      | var v =>
        simp only [substAtom, hθ, Term.singleton_concat, Finset.mem_singleton]
        ext <;> simp

/-- Substituting with the empty transformation `[]` leaves every term unchanged (`main.tex:886`). -/
@[simp]
theorem substTerm_empty (u : Term Var Typ Fld) :
    substTerm AbstractTransform.empty u = u :=
  substTerm_eq_self_of_assign_id (fun _ ↦ by simp) u

@[simp]
lemma substConstrKeys_empty (κ : NonemptyAtom Var Typ Fld) :
    substConstrKeys AbstractTransform.empty κ = {κ} := by
  cases κ with
  | mk b g =>
    cases b with
    | typ A => rfl
    | var x =>
      ext κ'
      simp only [substConstrKeys, AbstractTransform.empty_assign, Term.singleton_concatNonempty,
        Finset.mem_singleton]
      constructor <;> intro h <;> subst h <;> ext <;> simp

/-- Substituting a constraint with `[]` leaves it unchanged (`main.tex:898`). -/
@[simp]
theorem substConstr_empty (κ : NonemptyAtom Var Typ Fld) (u : Term Var Typ Fld) :
    substConstr AbstractTransform.empty κ u = {(κ, u)} := by
  simp [substConstr]

@[simp]
lemma substTerm_empty_term (θ : AbstractTransform Var Typ Fld) :
    substTerm θ ∅ = ∅ := by
  simp [substTerm]

@[simp]
lemma substTerm_singleton (θ : AbstractTransform Var Typ Fld) (α : Atom Var Typ Fld) :
    substTerm θ {α} = substAtom θ α := by
  simp [substTerm]

/-- Substitution of a variable atom `x.ε` yields `θ(x)`. -/
@[simp]
lemma substAtom_ofVar (θ : AbstractTransform Var Typ Fld) (x : Var) :
    substAtom θ (Atom.ofVar x) = θ.assign x := by
  simp [substAtom]

/-- Substitution of a type atom `A.ε` yields `{A}`. -/
@[simp]
lemma substAtom_ofTyp (θ : AbstractTransform Var Typ Fld) (A : Typ) :
    substAtom θ (Atom.ofTyp A) = {Atom.ofTyp A} := by
  ext α
  simp only [substAtom, Atom.ofTyp_base, Atom.ofTyp_graph, Finset.mem_singleton]
  constructor <;> intro h <;> subst h <;> ext <;> simp

/-- Substitution distributes over term join. -/
lemma substTerm_union (θ : AbstractTransform Var Typ Fld) (u v : Term Var Typ Fld) :
    substTerm θ (u ∪ v) = substTerm θ u ∪ substTerm θ v := by
  ext α
  simp only [substTerm, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨β, hβ | hβ, hα⟩
    · exact Or.inl ⟨β, hβ, hα⟩
    · exact Or.inr ⟨β, hβ, hα⟩
  · rintro (⟨β, hβ, hα⟩ | ⟨β, hβ, hα⟩)
    · exact ⟨β, Or.inl hβ, hα⟩
    · exact ⟨β, Or.inr hβ, hα⟩

/-- Monotonicity of `substAtom` in `θ`. -/
lemma substAtom_mono {θ₁ θ₂ : AbstractTransform Var Typ Fld} (hθ : θ₁ ≤ θ₂)
    (α : Atom Var Typ Fld) :
    substAtom θ₁ α ⊆ substAtom θ₂ α := by
  cases α with
  | mk b G =>
    cases b with
    | typ A => exact Finset.Subset.refl _
    | var x => exact Term.concat_mono (hθ.1 x) G

/-- Monotonicity of `substTerm` in both `θ` and `u`. -/
lemma substTerm_mono {θ₁ θ₂ : AbstractTransform Var Typ Fld} {u₁ u₂ : Term Var Typ Fld}
    (hθ : θ₁ ≤ θ₂) (hu : u₁ ⊆ u₂) :
    substTerm θ₁ u₁ ⊆ substTerm θ₂ u₂ := by
  intro β hβ
  rw [substTerm, Finset.mem_biUnion] at hβ ⊢
  rcases hβ with ⟨α, hα, hβα⟩
  exact ⟨α, hu hα, substAtom_mono hθ α hβα⟩

/-- Monotonicity of `substConstrKeys` in `θ`. -/
lemma substConstrKeys_mono {θ₁ θ₂ : AbstractTransform Var Typ Fld} (hθ : θ₁ ≤ θ₂)
    (κ : NonemptyAtom Var Typ Fld) :
    substConstrKeys θ₁ κ ⊆ substConstrKeys θ₂ κ := by
  cases κ with
  | mk b g =>
    cases b with
    | typ A => exact Finset.Subset.refl _
    | var x => exact Term.concatNonempty_mono (hθ.1 x) g

/-- Composition `σθ` of abstract transformations (Definition `def:comp`, `main.tex:902-928`).
Computes the three-step construction: substitute assignments and constraints of `σ` by `θ`,
union with `θ`, discard overridden variable assignments from `θ`, remove identity assignments
and bottom constraints (canonical in the total-function representation), and merge duplicate
constraint keys by join `∨`. -/
noncomputable def AbstractTransform.comp
    (σ θ : AbstractTransform Var Typ Fld) : AbstractTransform Var Typ Fld where
  assign x := substTerm θ (σ.assign x)
  constr κ :=
    θ.constr κ ∪
      (σ.finite_constr.toFinset.filter (fun κ' ↦ κ ∈ substConstrKeys θ κ')).biUnion
        (fun κ' ↦ substTerm θ (σ.constr κ'))
  finite_assign := by
    refine (σ.finite_assign.union θ.finite_assign).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    rw [hnot.1, substTerm_singleton, substAtom_ofVar, hnot.2] at hx
    exact hx rfl
  finite_constr := by
    set S : Finset (NonemptyAtom Var Typ Fld) :=
      σ.finite_constr.toFinset.biUnion (substConstrKeys θ)
    refine (θ.finite_constr.union S.finite_toSet).subset ?_
    intro κ hκ
    simp only [Set.mem_ofPred_eq] at hκ
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hθ : θ.constr κ = ∅ := by
      simp only [Set.mem_ofPred_eq, not_not] at hnot
      exact hnot.1
    have hfilt : σ.finite_constr.toFinset.filter (fun κ' ↦ κ ∈ substConstrKeys θ κ') = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro κ' hκ' hmem
      apply hnot.2
      simp only [Finset.mem_coe, S, Finset.mem_biUnion]
      exact ⟨κ', hκ', hmem⟩
    rw [hθ, hfilt] at hκ
    simp at hκ

@[simp]
lemma AbstractTransform.comp_assign (σ θ : AbstractTransform Var Typ Fld) (x : Var) :
    (σ.comp θ).assign x = substTerm θ (σ.assign x) := by rfl

lemma AbstractTransform.mem_comp_constr_iff (σ θ : AbstractTransform Var Typ Fld)
    (κ : NonemptyAtom Var Typ Fld) (α : Atom Var Typ Fld) :
    α ∈ (σ.comp θ).constr κ ↔
      α ∈ θ.constr κ ∨
        ∃ κ' : NonemptyAtom Var Typ Fld,
          κ ∈ substConstrKeys θ κ' ∧ α ∈ substTerm θ (σ.constr κ') := by
  simp only [AbstractTransform.comp, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  constructor
  · rintro (h | ⟨κ', ⟨_, hmem⟩, hα⟩)
    · exact Or.inl h
    · exact Or.inr ⟨κ', hmem, hα⟩
  · rintro (h | ⟨κ', hmem, hα⟩)
    · exact Or.inl h
    · refine Or.inr ⟨κ', ⟨?_, hmem⟩, hα⟩
      intro hempty
      rw [hempty, substTerm_empty_term] at hα
      exact Finset.notMem_empty α hα

lemma AbstractTransform.constr_subset_comp (σ θ : AbstractTransform Var Typ Fld)
    (κ : NonemptyAtom Var Typ Fld) :
    θ.constr κ ⊆ (σ.comp θ).constr κ := by
  intro α hα
  exact (σ.mem_comp_constr_iff θ κ α).mpr (Or.inl hα)

lemma AbstractTransform.subst_constr_subset_comp (σ θ : AbstractTransform Var Typ Fld)
    {κ' κ : NonemptyAtom Var Typ Fld} (hmem : κ ∈ substConstrKeys θ κ') :
    substTerm θ (σ.constr κ') ⊆ (σ.comp θ).constr κ := by
  intro α hα
  exact (σ.mem_comp_constr_iff θ κ α).mpr (Or.inr ⟨κ', hmem, hα⟩)

/-- Right identity of `[]` for composition of abstract transformations (`main.tex:671, 965`). -/
theorem AbstractTransform.comp_empty_right (σ : AbstractTransform Var Typ Fld) :
    σ.comp AbstractTransform.empty = σ := by
  ext x α
  · simp [AbstractTransform.comp_assign]
  · rw [AbstractTransform.mem_comp_constr_iff]
    simp only [AbstractTransform.empty_constr, Finset.notMem_empty, false_or,
      substConstrKeys_empty, Finset.mem_singleton, substTerm_empty]
    constructor
    · rintro ⟨κ', rfl, hα⟩
      exact hα
    · intro hα
      exact ⟨_, rfl, hα⟩

/-- Left identity of `[]` for composition of abstract transformations (`main.tex:671, 965`). -/
theorem AbstractTransform.comp_empty_left (σ : AbstractTransform Var Typ Fld) :
    AbstractTransform.empty.comp σ = σ := by
  ext x α
  · simp [AbstractTransform.comp_assign]
  · rw [AbstractTransform.mem_comp_constr_iff]
    simp

/-- Monotonicity of composition in both abstract transformations. -/
theorem AbstractTransform.comp_mono {σ₁ σ₂ θ₁ θ₂ : AbstractTransform Var Typ Fld}
    (hσ : σ₁ ≤ σ₂) (hθ : θ₁ ≤ θ₂) :
    σ₁.comp θ₁ ≤ σ₂.comp θ₂ := by
  rw [AbstractTransform.le_iff]
  refine ⟨fun x ↦ substTerm_mono hθ (hσ.1 x), fun κ α hα ↦ ?_⟩
  rw [AbstractTransform.mem_comp_constr_iff] at hα ⊢
  rcases hα with h | ⟨κ', hmem, hsub⟩
  · exact Or.inl (hθ.2 κ h)
  · exact Or.inr ⟨κ', substConstrKeys_mono hθ κ' hmem, substTerm_mono hθ (hσ.2 κ') hsub⟩

/-- Soundness of term substitution with respect to environment instantiation:
if `V₁ x ⊆ (θ x)[(V₀, F)]` for all variables `x`, then `u[(V₁, F)] ⊆ (uθ)[(V₀, F)]`. -/
theorem evalTerm_le_evalTerm_substTerm (flds : Typ → Set Fld)
    {θ : AbstractTransform Var Typ Fld} {V₀ V₁ : Var → Set Typ}
    {F : FieldEnv Typ Fld flds}
    (hV : ∀ x, V₁ x ⊆ evalTerm flds ⟨V₀, F⟩ (θ.assign x))
    (u : Term Var Typ Fld) :
    evalTerm flds ⟨V₁, F⟩ u ⊆
      evalTerm flds ⟨V₀, F⟩ (substTerm θ u) := by
  intro D hD
  simp only [evalTerm, Set.mem_iUnion, exists_prop] at hD
  rcases hD with ⟨α, hα, hDα⟩
  have hsub : D ∈ evalTerm flds ⟨V₀, F⟩ (substAtom θ α) := by
    cases α with
    | mk b G =>
      cases b with
      | typ A =>
        simp only [substAtom, evalTerm_singleton]
        exact hDα
      | var x =>
        simp only [evalAtom, Set.mem_iUnion, exists_prop] at hDα
        rcases hDα with ⟨A, hA, hDA⟩
        have hAθ := hV x hA
        simp only [evalTerm, Set.mem_iUnion, exists_prop] at hAθ
        rcases hAθ with ⟨β, hβ, hAβ⟩
        simp only [substAtom, evalTerm, Set.mem_iUnion, exists_prop]
        refine ⟨β.concat G, Term.mem_concat_iff.mpr ⟨β, hβ, rfl⟩, ?_⟩
        exact evalAtom_concat_mem flds hAβ hDA
  rw [substTerm, evalTerm_biUnion]
  exact Set.mem_biUnion hα hsub

/-- **Theorem 1 (Composition of abstract transformations, `main.tex:670-673`)**:
for any abstract transformations `σ` and `θ` and any typing environment `env`,
`σ(θ(env)) ⊑ (σθ)(env)`. -/
theorem evalTransform_comp_le (flds : Typ → Set Fld)
    (σ θ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    evalTransform flds σ (evalTransform flds θ env) ≤
      evalTransform flds (σ.comp θ) env := by
  set env₁ := evalTransform flds θ env
  set env₃ := evalTransform flds (σ.comp θ) env
  set V₀ := env.vpart
  set V₁ := env₁.vpart
  set F₃ := env₃.fpart
  -- Step 1: F₁ ≤ F₃
  have hF₁_le_F₃ : env₁.fpart ≤ F₃ := by
    refine evalTransform_fpart_le flds ?_ ?_
    · change env.fpart ≤ (evalTransform flds (σ.comp θ) env).fpart
      rw [evalTransform_fpart]
      exact le_evalTransformField flds (σ.comp θ) env
    · intro A f hf C hC
      rcases hC with hC | hC
      · exact hC
      · simp only [Set.mem_iUnion, exists_prop] at hC
        rcases hC with ⟨κ, htail, ⟨B, hB, hreach⟩, hmem⟩
        have hsub : evalTerm flds ⟨V₀, F₃⟩ (θ.constr κ) ⊆
            evalTerm flds ⟨V₀, F₃⟩ ((σ.comp θ).constr κ) :=
          evalTerm_mono flds le_rfl (σ.constr_subset_comp θ κ)
        exact evalTransform_fpart_constr_subset flds (σ.comp θ) env κ hf htail hB hreach
          (hsub hmem)
  -- Step 2: V₁ x ⊆ (θ x)[(V₀, F₃)]
  have hV₁ : ∀ x, V₁ x ⊆ evalTerm flds ⟨V₀, F₃⟩ (θ.assign x) := by
    intro x
    change (evalTransform flds θ env).vpart x ⊆ _
    rw [evalTransform_vpart]
    exact evalTerm_mono flds ⟨fun _ ↦ Set.Subset.rfl, hF₁_le_F₃⟩ (Finset.Subset.refl _)
  -- Step 3: F₂ ≤ F₃
  have hF₂_le_F₃ : (evalTransform flds σ env₁).fpart ≤ F₃ := by
    refine evalTransform_fpart_le flds hF₁_le_F₃ ?_
    intro A f hf C hC
    rcases hC with hC | hC
    · exact hC
    · simp only [Set.mem_iUnion, exists_prop] at hC
      rcases hC with ⟨κ, htail, ⟨B, hB, hreach⟩, hmem⟩
      have hCsubst : C ∈ evalTerm flds ⟨V₀, F₃⟩ (substTerm θ (σ.constr κ)) :=
        evalTerm_le_evalTerm_substTerm flds hV₁ (σ.constr κ) hmem
      cases hκ : κ with
      | mk b g =>
        subst hκ
        cases b with
        | typ B₀ =>
          have hkey : (⟨.typ B₀, g⟩ : NonemptyAtom Var Typ Fld) ∈
              substConstrKeys θ ⟨.typ B₀, g⟩ := by
            simp [substConstrKeys]
          have hsub : evalTerm flds ⟨V₀, F₃⟩ (substTerm θ (σ.constr ⟨.typ B₀, g⟩)) ⊆
              evalTerm flds ⟨V₀, F₃⟩ ((σ.comp θ).constr ⟨.typ B₀, g⟩) :=
            evalTerm_mono flds le_rfl (σ.subst_constr_subset_comp θ hkey)
          exact evalTransform_fpart_constr_subset flds (σ.comp θ) env ⟨.typ B₀, g⟩ hf htail
            hB hreach (hsub hCsubst)
        | var x =>
          have hBx : B ∈ V₁ x := by
            simpa [evalAtom, evalTypAtom] using hB
          have hBθ := hV₁ x hBx
          simp only [evalTerm, Set.mem_iUnion, exists_prop] at hBθ
          rcases hBθ with ⟨β, hβ, hBβ⟩
          set κ' := β.concatNonempty g
          have hkey : κ' ∈ substConstrKeys θ ⟨.var x, g⟩ :=
            Term.mem_concatNonempty_iff.mpr ⟨β, hβ, rfl⟩
          have htail' : κ'.graph.tail = f := by
            simpa [κ'] using htail
          have hsub : evalTerm flds ⟨V₀, F₃⟩ (substTerm θ (σ.constr ⟨.var x, g⟩)) ⊆
              evalTerm flds ⟨V₀, F₃⟩ ((σ.comp θ).constr κ') :=
            evalTerm_mono flds le_rfl (σ.subst_constr_subset_comp θ hkey)
          cases hβ_eq : β with
          | mk b' G' =>
            subst hβ_eq
            have hgtail : g.tail = f := htail
            have hstep : ∃ B' ∈ evalAtom flds ⟨V₀, F₃⟩ ⟨κ'.base, .empty⟩,
                (A, f) ∈ reachableFields flds B' κ'.graph.head κ'.graph.edges F₃ := by
              cases b' with
              | typ A' =>
                refine ⟨A', by simp [κ', evalAtom, evalTypAtom], ?_⟩
                have hreach' := reachable_concat_of_mem_evalTypAtom flds hBβ
                  (hgtail.symm ▸ hreach) (hgtail.symm ▸ hf)
                rw [FieldGraph.concatNonempty_tail, hgtail] at hreach'
                simpa [κ'] using hreach'
              | var y =>
                simp only [evalAtom, Set.mem_iUnion, exists_prop] at hBβ
                rcases hBβ with ⟨A', hA'y, hBA'⟩
                refine ⟨A', by simpa [κ', evalAtom, evalTypAtom] using hA'y, ?_⟩
                have hreach' := reachable_concat_of_mem_evalTypAtom flds hBA'
                  (hgtail.symm ▸ hreach) (hgtail.symm ▸ hf)
                rw [FieldGraph.concatNonempty_tail, hgtail] at hreach'
                simpa [κ'] using hreach'
            rcases hstep with ⟨B', hB', hreach'⟩
            exact evalTransform_fpart_constr_subset flds (σ.comp θ) env κ' hf htail' hB' hreach'
              (hsub hCsubst)
  -- Step 4: V₂ ≤ V₃
  refine ⟨fun x C hC ↦ ?_, hF₂_le_F₃⟩
  rw [evalTransform_vpart] at hC ⊢
  have h1 : C ∈ evalTerm flds ⟨V₁, F₃⟩ (σ.assign x) :=
    evalTerm_mono flds (env₁ := ⟨V₁, (evalTransform flds σ env₁).fpart⟩) (env₂ := ⟨V₁, F₃⟩)
      ⟨fun _ ↦ Set.Subset.rfl, hF₂_le_F₃⟩ (Finset.Subset.refl _) hC
  exact evalTerm_le_evalTerm_substTerm flds hV₁ (σ.assign x) h1

/-- **Theorem 2 (Join of abstract transformations, `main.tex:679-682`)**:
for any abstract transformations `σ` and `θ` and any typing environment `env`,
`σ(env) ⊔ θ(env) ⊑ (σ ∨ θ)(env)`. -/
theorem evalTransform_join_le (flds : Typ → Set Fld)
    (σ θ : AbstractTransform Var Typ Fld) (env : Env Var Typ Fld flds) :
    evalTransform flds σ env ⊔ evalTransform flds θ env ≤
      evalTransform flds (σ.join θ) env := by
  refine sup_le ?_ ?_
  · exact evalTransform_mono flds (le_sup_left : σ ≤ σ ⊔ θ) le_rfl
  · exact evalTransform_mono flds (le_sup_right : θ ≤ σ ⊔ θ) le_rfl

end Composition

end Papers.arxiv_2209_02147

end
