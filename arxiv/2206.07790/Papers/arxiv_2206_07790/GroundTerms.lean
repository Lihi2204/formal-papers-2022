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

public import Mathlib.Data.Finset.Range
public import Papers.arxiv_2206_07790.Defs
public import Papers.arxiv_2206_07790.Derived
public import Papers.arxiv_2206_07790.Foldings
public import Papers.arxiv_2206_07790.PartialTrans
import Mathlib.Data.Set.Finite.Lattice

/-!
# Ground Terms, Base Tuples, and Valid Terms for the Representation Theorem

Formalization of Section 6.1 (first part) of Jens Kötters and Stefan E. Schmidt,
*Orbital Semilattices* (`arXiv:2206.07790v1`), proved under standard Lean axioms.

## Main declarations

* `GroundTerm`: ground terms over $S^V$, with `arity`, `head`, `height`, `subtermsList`, and
  `subterms`.
* `IsSubtermClosed`, `subtermClosure`: subterm-closed sets and the finite closure $A^\downarrow$.
* `IsBaseTuple`, `etaTuple`, `tildeKappa`, `baseTupleOf`, `tildeAlpha`: base tuples, $\eta_t$,
  $\tilde{\kappa}$, canonical base tuple $b_t$, and $\tilde{\alpha}$.
* `validTermStage`, `validTermSet`, `mem_validTermSet_iff`: the stages $H^{(k)}$, their union $H$,
  and the recursive characterization of $H$.
* `dom_tildeKappa`, `tildeKappa_comp_bijection`, `tildeKappa_of_isOplus`,
  `tildeAlpha_eq_of_ran_eq`: domain, bijection, and $\oplus$-laws for $\tilde{\kappa}$, and
  base-tuple independence of $\tilde{\alpha}$.

## Source correspondence

* `arxiv.tex` Section 6.1: `GroundTerm`, `GroundTerm.head_dom`.
* `arxiv.tex` Section 6.1: `etaTuple`, `tildeKappa`,
  `baseTupleOf`, `tildeAlpha`.
* `arxiv.tex` Section 6.1: `validTermStage`, `validTermSet`,
  `mem_validTermSet_iff`.
* `arxiv.tex` Section 6.1:
  `dom_tildeKappa`, `tildeKappa_comp_bijection`, `tildeKappa_of_isOplus`.
* `arxiv.tex` Section 6.1: `tildeAlpha_eq_of_ran_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_07790

universe u

open NamedTuple OrbitalSemilattice

/-! ### Ground terms over the orbital signature $S^V$ -/

/-- A ground term $vt_1\dots t_n \in \mathrm{GT}(S^V)$ over the algebraic signature $S^V$
associated with an orbital semilattice `V`, where $v \in S^V_n$ satisfies
$\mathrm{dom}(v) = \{x_1, \dots, x_{n+1}\}$ and $t_1, \dots, t_n$ are ground terms. -/
inductive GroundTerm (V : Type u) [OrbitalSemilattice V] : Type u
  | app (n : ℕ) (v : V) (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
        (args : Fin n → GroundTerm V) : GroundTerm V

namespace GroundTerm

section

variable {V : Type u} [OrbitalSemilattice V]

/-- The arity $n$ of the head symbol of a ground term $vt_1\dots t_n$. -/
def arity : GroundTerm V → ℕ
  | .app n _ _ _ => n

@[simp]
theorem arity_app (n : ℕ) (v : V) (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) : (GroundTerm.app n v hv args).arity = n := by rfl

/-- The head symbol $v \in S^V_n$ of a ground term $vt_1\dots t_n$. -/
def head : GroundTerm V → V
  | .app _ v _ _ => v

@[simp]
theorem head_app (n : ℕ) (v : V) (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) : (GroundTerm.app n v hv args).head = v := by rfl

/-- The domain of the head symbol of `t` is `{0, ..., t.arity}`. -/
theorem head_dom (t : GroundTerm V) :
    OrbitalSemilattice.dom t.head = (Finset.range (t.arity + 1) : Set ℕ) := by
  cases t with | app _ _ hv _ => exact hv

/-- The head symbol of every ground term is nonzero. -/
theorem head_ne_bot (t : GroundTerm V) : t.head ≠ ⊥ :=
  ne_bot_iff_dom_finite.2 (t.head_dom ▸ (Finset.range (t.arity + 1)).finite_toSet)

/-- The height of a ground term, with constants having height `1`. -/
def height : GroundTerm V → ℕ
  | .app _ _ _ args => (Finset.univ.sup fun i ↦ (args i).height) + 1

/-- Recursive equation for the height of an application ground term. -/
theorem height_app (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    (GroundTerm.app n v hv args).height = (Finset.univ.sup fun i ↦ (args i).height) + 1 := by
  rfl

/-- Every immediate subterm has strictly smaller height than the compound term. -/
theorem height_arg_lt (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) (i : Fin n) :
    (args i).height < (GroundTerm.app n v hv args).height := by
  rw [height_app]
  exact Nat.lt_succ_of_le (Finset.le_sup (f := fun j ↦ (args j).height) (Finset.mem_univ i))

/-- A compound ground term is distinct from each of its immediate subterms. -/
theorem ne_arg (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) (i : Fin n) : GroundTerm.app n v hv args ≠ args i :=
  fun h ↦ lt_irrefl _ (h ▸ height_arg_lt n v hv args i)

/-- The list of all subterms of a ground term `t` (including `t` itself). -/
def subtermsList : GroundTerm V → List (GroundTerm V)
  | .app n v hv args =>
    GroundTerm.app n v hv args :: (List.ofFn fun i ↦ (args i).subtermsList).flatten

/-- Recursive equation for `subtermsList` on an application ground term. -/
theorem subtermsList_app (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    (GroundTerm.app n v hv args).subtermsList =
      GroundTerm.app n v hv args :: (List.ofFn fun i ↦ (args i).subtermsList).flatten := by rfl

/-- The set of all subterms of a ground term `t`. -/
def subterms (t : GroundTerm V) : Set (GroundTerm V) := {s | s ∈ t.subtermsList}

theorem subterms_def (t : GroundTerm V) : t.subterms = {s | s ∈ t.subtermsList} := by rfl

theorem mem_subterms_iff {t s : GroundTerm V} : s ∈ t.subterms ↔ s ∈ t.subtermsList := Iff.rfl

/-- Membership characterization for `subterms` on an application term. -/
theorem mem_subterms_app (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) (s : GroundTerm V) :
    s ∈ (GroundTerm.app n v hv args).subterms ↔
      s = GroundTerm.app n v hv args ∨ ∃ i : Fin n, s ∈ (args i).subterms := by
  rw [mem_subterms_iff, subtermsList_app, List.mem_cons, List.mem_flatten]
  constructor
  · rintro (rfl | ⟨l, hl, hsl⟩)
    · exact Or.inl rfl
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl; exact Or.inr ⟨i, hsl⟩
  · rintro (rfl | ⟨i, hsi⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨(args i).subtermsList, List.mem_ofFn.2 ⟨i, rfl⟩, hsi⟩

/-- Every ground term is a subterm of itself. -/
theorem self_mem_subterms (t : GroundTerm V) : t ∈ t.subterms := by
  cases t with | app n v hv args => exact (mem_subterms_app n v hv args _).2 (Or.inl rfl)

/-- Every immediate argument of an application term is a subterm of it. -/
theorem arg_mem_subterms (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) (i : Fin n) :
    args i ∈ (GroundTerm.app n v hv args).subterms :=
  (mem_subterms_app n v hv args (args i)).2 (Or.inr ⟨i, self_mem_subterms (args i)⟩)

/-- The subterm relation is transitive. -/
theorem subterms_trans {s t u : GroundTerm V} (hst : s ∈ t.subterms) (htu : t ∈ u.subterms) :
    s ∈ u.subterms := by
  induction u using GroundTerm.rec with
  | app n v hv args ih =>
    rw [mem_subterms_app] at htu ⊢
    rcases htu with rfl | ⟨i, hti⟩
    · exact (mem_subterms_app n v hv args s).1 hst
    · exact Or.inr ⟨i, ih i hti⟩

/-- Every ground term has finitely many subterms. -/
theorem subterms_finite (t : GroundTerm V) : t.subterms.Finite := by
  classical
  have h : t.subterms = (t.subtermsList.toFinset : Set (GroundTerm V)) := by
    ext s; simp [mem_subterms_iff]
  exact h ▸ Finset.finite_toSet _

/-- Every subterm of `t` has height at most the height of `t`. -/
theorem height_le_of_mem_subterms {s t : GroundTerm V} (h : s ∈ t.subterms) :
    s.height ≤ t.height := by
  induction t using GroundTerm.rec with
  | app n v hv args ih =>
    rcases (mem_subterms_app n v hv args s).1 h with rfl | ⟨i, hsi⟩
    · exact le_rfl
    · exact le_trans (ih i hsi) (le_of_lt (height_arg_lt n v hv args i))

/-- Every proper subterm of `t` has strictly smaller height than `t`. -/
theorem height_lt_of_mem_subterms_of_ne {s t : GroundTerm V}
    (h : s ∈ t.subterms) (hne : s ≠ t) : s.height < t.height := by
  cases t with
  | app n v hv args =>
    rcases (mem_subterms_app n v hv args s).1 h with rfl | ⟨i, hsi⟩
    · exact (hne rfl).elim
    · exact lt_of_le_of_lt (height_le_of_mem_subterms hsi) (height_arg_lt n v hv args i)

/-- A subterm of `t` having the same height as `t` must equal `t`. -/
theorem eq_of_mem_subterms_of_height_eq {s t : GroundTerm V}
    (h : s ∈ t.subterms) (hh : s.height = t.height) : s = t :=
  by_contra fun hne ↦ ne_of_lt (height_lt_of_mem_subterms_of_ne h hne) hh

/-- A compound term is never a subterm of any of its immediate arguments. -/
theorem not_mem_subterms_arg (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) (i : Fin n) :
    GroundTerm.app n v hv args ∉ (args i).subterms :=
  fun h ↦ not_lt_of_ge (height_le_of_mem_subterms h) (height_arg_lt n v hv args i)

end

end GroundTerm

/-! ### Subterm-closed sets and subterm closure $A^\downarrow$ -/

section

variable {V : Type u} [OrbitalSemilattice V]

/-- A set `B` of ground terms is subterm-closed if every immediate subterm of a term in `B`
also belongs to `B`. -/
def IsSubtermClosed (B : Set (GroundTerm V)) : Prop :=
  ∀ {n v hv args}, GroundTerm.app n v hv args ∈ B → ∀ i, args i ∈ B

theorem isSubtermClosed_iff {B : Set (GroundTerm V)} :
    IsSubtermClosed B ↔ ∀ {n v hv args}, GroundTerm.app n v hv args ∈ B → ∀ i, args i ∈ B :=
  Iff.rfl

/-- A subterm-closed set containing `t` contains all subterms of `t`. -/
theorem mem_of_mem_subterms_of_isSubtermClosed {B : Set (GroundTerm V)} (hB : IsSubtermClosed B)
    {s t : GroundTerm V} (ht : t ∈ B) (hs : s ∈ t.subterms) : s ∈ B := by
  induction t using GroundTerm.rec with
  | app n v hv args ih =>
    rw [GroundTerm.mem_subterms_app] at hs
    rcases hs with rfl | ⟨i, hsi⟩
    · exact ht
    · exact ih i (hB ht i) hsi

/-- The empty set of ground terms is subterm-closed. -/
theorem isSubtermClosed_empty : IsSubtermClosed (∅ : Set (GroundTerm V)) :=
  fun h _ ↦ h.elim

/-- The intersection of two subterm-closed sets is subterm-closed. -/
theorem isSubtermClosed_inter {B₁ B₂ : Set (GroundTerm V)}
    (h₁ : IsSubtermClosed B₁) (h₂ : IsSubtermClosed B₂) : IsSubtermClosed (B₁ ∩ B₂) :=
  fun h i ↦ ⟨h₁ h.1 i, h₂ h.2 i⟩

/-- The union of two subterm-closed sets is subterm-closed. -/
theorem isSubtermClosed_union {B₁ B₂ : Set (GroundTerm V)}
    (h₁ : IsSubtermClosed B₁) (h₂ : IsSubtermClosed B₂) : IsSubtermClosed (B₁ ∪ B₂) :=
  fun h i ↦ h.elim (fun h' ↦ Or.inl (h₁ h' i)) (fun h' ↦ Or.inr (h₂ h' i))

/-- The subterm closure $A^\downarrow$ of a set `A` of ground terms. -/
def subtermClosure (A : Set (GroundTerm V)) : Set (GroundTerm V) :=
  ⋃ t ∈ A, t.subterms

theorem subtermClosure_def (A : Set (GroundTerm V)) :
    subtermClosure A = ⋃ t ∈ A, t.subterms := by rfl

@[simp]
theorem mem_subtermClosure_iff {A : Set (GroundTerm V)} {s : GroundTerm V} :
    s ∈ subtermClosure A ↔ ∃ t ∈ A, s ∈ t.subterms := by
  simp [subtermClosure]

/-- Every set of ground terms is contained in its subterm closure. -/
theorem subset_subtermClosure (A : Set (GroundTerm V)) : A ⊆ subtermClosure A :=
  fun t ht ↦ mem_subtermClosure_iff.2 ⟨t, ht, t.self_mem_subterms⟩

/-- The subterm closure $A^\downarrow$ is subterm-closed. -/
theorem isSubtermClosed_subtermClosure (A : Set (GroundTerm V)) :
    IsSubtermClosed (subtermClosure A) := by
  intro n v hv args h i
  obtain ⟨t, htA, hsub⟩ := mem_subtermClosure_iff.1 h
  exact mem_subtermClosure_iff.2
    ⟨t, htA, GroundTerm.subterms_trans (GroundTerm.arg_mem_subterms n v hv args i) hsub⟩

/-- The subterm closure $A^\downarrow$ is the smallest subterm-closed superset of `A`. -/
theorem subtermClosure_minimal {A B : Set (GroundTerm V)}
    (hAB : A ⊆ B) (hB : IsSubtermClosed B) : subtermClosure A ⊆ B := by
  intro s hs
  obtain ⟨t, htA, hst⟩ := mem_subtermClosure_iff.1 hs
  exact mem_of_mem_subterms_of_isSubtermClosed hB (hAB htA) hst

/-- The subterm closure operator is monotone. -/
theorem subtermClosure_mono {A₁ A₂ : Set (GroundTerm V)} (h : A₁ ⊆ A₂) :
    subtermClosure A₁ ⊆ subtermClosure A₂ := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := mem_subtermClosure_iff.1 hs
  exact mem_subtermClosure_iff.2 ⟨t, h ht, hst⟩

/-- The subterm closure of a finite set of ground terms is finite. -/
theorem subtermClosure_finite {A : Set (GroundTerm V)} (hA : A.Finite) :
    (subtermClosure A).Finite :=
  Set.Finite.biUnion hA fun t _ ↦ t.subterms_finite

/-- A subterm-closed set equals its own subterm closure. -/
theorem subtermClosure_eq_self_of_isSubtermClosed {B : Set (GroundTerm V)}
    (hB : IsSubtermClosed B) : subtermClosure B = B :=
  Set.Subset.antisymm (subtermClosure_minimal Set.Subset.rfl hB) (subset_subtermClosure B)

/-- The subterm closure of the empty set is empty. -/
@[simp]
theorem subtermClosure_empty : subtermClosure (∅ : Set (GroundTerm V)) = ∅ := by
  ext s; simp

/-- The subterm closure of a singleton `{t}` is the set of subterms of `t`. -/
theorem subtermClosure_singleton (t : GroundTerm V) : subtermClosure {t} = t.subterms := by
  ext s; simp

/-- Recursive decomposition of the subterm closure of a single application term. -/
theorem subtermClosure_app (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    subtermClosure {GroundTerm.app n v hv args} =
      insert (GroundTerm.app n v hv args) (subtermClosure (Set.range args)) := by
  ext s
  simp only [subtermClosure_singleton, GroundTerm.mem_subterms_app, Set.mem_insert_iff,
    mem_subtermClosure_iff, Set.mem_range]
  exact ⟨fun h ↦ h.elim Or.inl (fun ⟨i, hsi⟩ ↦ Or.inr ⟨args i, ⟨i, rfl⟩, hsi⟩),
    fun h ↦ h.elim Or.inl (fun ⟨_, ⟨i, rfl⟩, hsi⟩ ↦ Or.inr ⟨i, hsi⟩)⟩

/-- A compound term does not belong to the subterm closure of its immediate arguments. -/
theorem not_mem_subtermClosure_args (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    GroundTerm.app n v hv args ∉ subtermClosure (Set.range args) := by
  intro h
  obtain ⟨_, ⟨i, rfl⟩, hsub⟩ := mem_subtermClosure_iff.1 h
  exact GroundTerm.not_mem_subterms_arg n v hv args i hsub

/-! ### Base tuples, $\eta_t$, $\tilde{\kappa}$, and $\tilde{\alpha}$ -/

/-- A named tuple of ground terms is a base tuple ($b \in \mathrm{BTup}(\mathrm{GT}(S^V))$) if
it is injective and its range is subterm-closed. -/
def IsBaseTuple (b : NamedTuple (GroundTerm V)) : Prop :=
  b.Injective ∧ IsSubtermClosed b.ran

theorem isBaseTuple_iff {b : NamedTuple (GroundTerm V)} :
    IsBaseTuple b ↔ b.Injective ∧ IsSubtermClosed b.ran := Iff.rfl

/-- The empty named tuple is a base tuple. -/
theorem isBaseTuple_empty : IsBaseTuple (NamedTuple.empty : NamedTuple (GroundTerm V)) :=
  ⟨injective_empty, by rw [ran_empty]; exact isSubtermClosed_empty⟩

/-- Astricting a base tuple to a subterm-closed set produces a base tuple. -/
theorem isBaseTuple_astrict {b : NamedTuple (GroundTerm V)} (hb : IsBaseTuple b)
    {Z : Set (GroundTerm V)} (hZ : IsSubtermClosed Z) : IsBaseTuple (b.astrict Z) :=
  ⟨injective_of_le (astrict_le b Z) hb.1,
    by rw [ran_astrict]; exact isSubtermClosed_inter hb.2 hZ⟩

/-- The structural named tuple $\eta_{vt_1\dots t_n} =
\langle x_1 : t_1, \dots, x_n : t_n, x_{n+1} : vt_1\dots t_n \rangle$ associated with a ground
term. -/
def etaTuple : GroundTerm V → NamedTuple (GroundTerm V)
  | .app n v hv args =>
    NamedTuple.ofFin (fun i : Fin (n + 1) ↦
      if h : i.1 < n then args ⟨i.1, h⟩ else GroundTerm.app n v hv args)

/-- The domain of $\eta_t$ is `{0, ..., t.arity}`. -/
theorem dom_etaTuple (t : GroundTerm V) :
    (etaTuple t).dom = (Finset.range (t.arity + 1) : Set ℕ) := by
  cases t with | app _ _ _ _ => exact dom_ofFin _

/-- The finite domain of $\eta_t$ is `Finset.range (t.arity + 1)`. -/
@[simp]
theorem domFinset_etaTuple (t : GroundTerm V) :
    (etaTuple t).domFinset = Finset.range (t.arity + 1) := by
  cases t with | app _ _ _ _ => simp [etaTuple]

/-- Graph membership characterization for $\eta_{vt_1\dots t_n}$. -/
theorem mem_toPFun_etaTuple (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) (x : ℕ) (s : GroundTerm V) :
    s ∈ (etaTuple (GroundTerm.app n v hv args)).toPFun x ↔
      (∃ h : x < n, args ⟨x, h⟩ = s) ∨ (x = n ∧ GroundTerm.app n v hv args = s) := by
  rw [etaTuple, mem_toPFun_ofFin]
  constructor
  · rintro ⟨hx, heq⟩
    by_cases hlt : x < n
    · simp only [hlt, ↓reduceDIte] at heq
      exact Or.inl ⟨hlt, heq⟩
    · simp only [hlt, ↓reduceDIte] at heq
      exact Or.inr ⟨by omega, heq⟩
  · rintro (⟨hlt, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Nat.lt_succ_of_lt hlt, by simp [hlt]⟩
    · exact ⟨Nat.lt_succ_self x, by simp⟩

/-- The range of $\eta_{vt_1\dots t_n}$ consists of the term and its immediate arguments. -/
theorem ran_etaTuple (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    (etaTuple (GroundTerm.app n v hv args)).ran =
      insert (GroundTerm.app n v hv args) (Set.range args) := by
  ext s
  simp only [mem_ran_iff, mem_toPFun_etaTuple, Set.mem_insert_iff, Set.mem_range]
  constructor
  · rintro ⟨x, ⟨hlt, rfl⟩ | ⟨_, rfl⟩⟩
    · exact Or.inr ⟨⟨x, hlt⟩, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨n, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨i.1, Or.inl ⟨i.2, rfl⟩⟩

/-- Restricting $\eta_{vt_1\dots t_n}$ to the first `n` variables recovers the argument tuple. -/
theorem etaTuple_restrict_range (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    (etaTuple (GroundTerm.app n v hv args)).restrict (Finset.range n : Set ℕ) =
      NamedTuple.ofFin args := by
  apply ext_mem
  intro x s
  simp only [mem_toPFun_restrict, Finset.mem_coe, Finset.mem_range, mem_toPFun_etaTuple,
    mem_toPFun_ofFin]
  constructor
  · rintro ⟨hx, ⟨hlt, rfl⟩ | ⟨rfl, _⟩⟩
    · exact ⟨hlt, rfl⟩
    · omega
  · rintro ⟨hx, rfl⟩
    exact ⟨hx, Or.inl ⟨hx, rfl⟩⟩

/-- The last coordinate `n` of $\eta_{vt_1\dots t_n}$ maps to $vt_1\dots t_n$. -/
theorem mem_toPFun_etaTuple_last (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    GroundTerm.app n v hv args ∈ (etaTuple (GroundTerm.app n v hv args)).toPFun n :=
  (mem_toPFun_etaTuple n v hv args n _).2 (Or.inr ⟨rfl, rfl⟩)

/-- $\eta_{vt_1\dots t_n}$ is injective iff the arguments $t_1, \dots, t_n$ are distinct. -/
theorem injective_etaTuple_iff (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    (etaTuple (GroundTerm.app n v hv args)).Injective ↔ Function.Injective args := by
  rw [injective_iff]
  constructor
  · intro hinj i j hij
    have hi : args i ∈ (etaTuple (GroundTerm.app n v hv args)).toPFun i.1 :=
      (mem_toPFun_etaTuple n v hv args i.1 (args i)).2 (Or.inl ⟨i.2, rfl⟩)
    have hj : args i ∈ (etaTuple (GroundTerm.app n v hv args)).toPFun j.1 :=
      (mem_toPFun_etaTuple n v hv args j.1 (args i)).2 (Or.inl ⟨j.2, hij.symm⟩)
    exact Fin.ext (hinj i.1 j.1 (args i) hi hj)
  · intro hinj x₁ x₂ s h₁ h₂
    rw [mem_toPFun_etaTuple] at h₁ h₂
    rcases h₁ with ⟨hx₁, rfl⟩ | ⟨hx₁, rfl⟩
    · rcases h₂ with ⟨hx₂, heq⟩ | ⟨_, heq⟩
      · exact congrArg Fin.val (hinj heq.symm)
      · exact (GroundTerm.ne_arg n v hv args ⟨x₁, hx₁⟩ heq).elim
    · rcases h₂ with ⟨hx₂, heq⟩ | ⟨hx₂, _⟩
      · exact (GroundTerm.ne_arg n v hv args ⟨x₂, hx₂⟩ heq.symm).elim
      · exact hx₁.trans hx₂.symm

/-- The canonical right inverse $\eta_{vt_1\dots t_n}^{-r}$ maps $vt_1\dots t_n$ to `n`,
regardless of whether the arguments are pairwise distinct. -/
theorem rightInv_etaTuple_self (n : ℕ) (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ))
    (args : Fin n → GroundTerm V) :
    n ∈ (etaTuple (GroundTerm.app n v hv args)).rightInv (GroundTerm.app n v hv args) := by
  classical
  have hran : GroundTerm.app n v hv args ∈ (etaTuple (GroundTerm.app n v hv args)).ran :=
    mem_ran_iff.2 ⟨n, mem_toPFun_etaTuple_last n v hv args⟩
  refine mem_rightInv_iff.2 ⟨hran, ?_⟩
  have hspec := Nat.find_spec (mem_ran_iff.1 hran)
  rw [mem_toPFun_etaTuple] at hspec
  rcases hspec with ⟨hlt, heq⟩ | ⟨hx, _⟩
  · exact (GroundTerm.ne_arg n v hv args ⟨_, hlt⟩ heq.symm).elim
  · exact hx

/-- For every ground term `t`, its arity belongs to `(etaTuple t).rightInv t`. -/
theorem arity_mem_rightInv_etaTuple_self (t : GroundTerm V) :
    t.arity ∈ (etaTuple t).rightInv t := by
  cases t with | app n v hv args => exact rightInv_etaTuple_self n v hv args

/-- If `B` is subterm-closed and `t ∈ B`, then the range of $\eta_t$ is contained in `B`. -/
theorem ran_etaTuple_subset_of_isSubtermClosed {B : Set (GroundTerm V)} (hB : IsSubtermClosed B)
    {t : GroundTerm V} (ht : t ∈ B) : (etaTuple t).ran ⊆ B := by
  cases t with
  | app n v hv args =>
    rw [ran_etaTuple]
    rintro s (rfl | ⟨i, rfl⟩)
    · exact ht
    · exact hB ht i

/-- If `b₁ ≤ b` with `b` injective and `b₁.ran` subterm-closed, then
$\eta_t^{-r} \circ b = \eta_t^{-r} \circ b_1$ for every $t \in \mathrm{rng}(b_1)$. -/
theorem rightInvComp_etaTuple_eq_of_le {b₁ b : NamedTuple (GroundTerm V)}
    (hb : b.Injective) (hb₁ : IsSubtermClosed b₁.ran) (hle : b₁ ≤ b)
    {t : GroundTerm V} (ht : t ∈ b₁.ran) :
    (etaTuple t).rightInvComp b = (etaTuple t).rightInvComp b₁ := by
  apply ext_mem
  intro x y
  simp only [mem_toPFun_rightInvComp]
  constructor
  · rintro ⟨s, hsb, hys⟩
    have hs_eta : s ∈ (etaTuple t).ran := mem_ran_iff.2 ⟨y, mem_toPFun_of_mem_rightInv hys⟩
    obtain ⟨x', hsx'⟩ := mem_ran_iff.1 (ran_etaTuple_subset_of_isSubtermClosed hb₁ ht hs_eta)
    have hxx' : x = x' := injective_iff.1 hb x x' s hsb (hle x' s hsx')
    exact ⟨s, hxx' ▸ hsx', hys⟩
  · rintro ⟨s, hsb₁, hys⟩
    exact ⟨s, hle x s hsb₁, hys⟩

/-- The valuation $\tilde{\kappa}(b) := \bigwedge_{vt_1\dots t_n \in \mathrm{rng}(b)}
v \cdot (\eta_{vt_1\dots t_n}^{-r} \circ b)$ on named tuples of ground terms. -/
noncomputable def tildeKappa (b : NamedTuple (GroundTerm V)) : V :=
  b.ranFinset.inf (fun t ↦ OrbitalSemilattice.rmul t.head ((etaTuple t).rightInvComp b))

theorem tildeKappa_def (b : NamedTuple (GroundTerm V)) :
    tildeKappa b =
      b.ranFinset.inf (fun t ↦ OrbitalSemilattice.rmul t.head ((etaTuple t).rightInvComp b)) := by
  rfl

/-- The valuation $\tilde{\kappa}$ sends the empty tuple to $\top$. -/
@[simp]
theorem tildeKappa_empty : tildeKappa (NamedTuple.empty : NamedTuple (GroundTerm V)) = ⊤ := by
  rw [tildeKappa_def]
  have hran : (NamedTuple.empty : NamedTuple (GroundTerm V)).ranFinset = ∅ := by ext t; simp
  rw [hran, Finset.inf_empty]

/-- Canonical base tuple $b_t$ associated with a named tuple `t`, having range
$\mathrm{rng}(t)^\downarrow$. -/
noncomputable def baseTupleOf (t : NamedTuple (GroundTerm V)) : NamedTuple (GroundTerm V) :=
  (exists_injective_with_ran (subtermClosure_finite t.ran_finite)).choose

/-- The canonical base tuple $b_t$ is injective. -/
theorem injective_baseTupleOf (t : NamedTuple (GroundTerm V)) : (baseTupleOf t).Injective :=
  (exists_injective_with_ran (subtermClosure_finite t.ran_finite)).choose_spec.1

/-- The range of $b_t$ equals $\mathrm{rng}(t)^\downarrow$. -/
theorem ran_baseTupleOf (t : NamedTuple (GroundTerm V)) :
    (baseTupleOf t).ran = subtermClosure t.ran :=
  (exists_injective_with_ran (subtermClosure_finite t.ran_finite)).choose_spec.2

/-- The canonical tuple $b_t$ is a base tuple. -/
theorem isBaseTuple_baseTupleOf (t : NamedTuple (GroundTerm V)) : IsBaseTuple (baseTupleOf t) :=
  ⟨injective_baseTupleOf t, ran_baseTupleOf t ▸ isSubtermClosed_subtermClosure t.ran⟩

/-- The canonical base tuple of the empty named tuple is empty. -/
@[simp]
theorem baseTupleOf_empty :
    baseTupleOf (NamedTuple.empty : NamedTuple (GroundTerm V)) = NamedTuple.empty := by
  rw [eq_empty_iff_dom_empty]
  ext x
  simp only [mem_dom_iff, Set.mem_empty_iff_false, iff_false, not_exists]
  intro t ht
  have hmem : t ∈ (baseTupleOf (NamedTuple.empty : NamedTuple (GroundTerm V))).ran :=
    mem_ran_iff.2 ⟨x, ht⟩
  rw [ran_baseTupleOf, ran_empty, subtermClosure_empty] at hmem
  exact hmem

/-- The pre-labeling $\tilde{\alpha}(t) := \tilde{\kappa}(b_t) \cdot (b_t^{-1} \circ t)$
on named tuples of ground terms. -/
noncomputable def tildeAlpha (t : NamedTuple (GroundTerm V)) : V :=
  OrbitalSemilattice.rmul (tildeKappa (baseTupleOf t)) ((baseTupleOf t).rightInvComp t)

theorem tildeAlpha_def (t : NamedTuple (GroundTerm V)) :
    tildeAlpha t =
      OrbitalSemilattice.rmul (tildeKappa (baseTupleOf t)) ((baseTupleOf t).rightInvComp t) := by
  rfl

/-- The pre-labeling $\tilde{\alpha}$ sends the empty tuple to $\top$. -/
@[simp]
theorem tildeAlpha_empty : tildeAlpha (NamedTuple.empty : NamedTuple (GroundTerm V)) = ⊤ := by
  rw [tildeAlpha_def, baseTupleOf_empty, tildeKappa_empty, top_rmul]

end

/-! ### Inductive valid terms $H^{(k)}$ and $H$ -/

/-- The `k`-th inductive stage $H^{(k)}$ of valid ground terms over `V`. -/
def validTermStage (V : Type*) [OrbitalSemilattice V] : ℕ → Set (GroundTerm V)
  | 0 => ∅
  | k + 1 =>
    validTermStage V k ∪
      {t | ∃ n v hv args, t = GroundTerm.app n v hv args ∧
        (∀ i, args i ∈ validTermStage V k) ∧ Function.Injective args ∧
        OrbitalSemilattice.rmul v (NamedTuple.partialId (Finset.range n)) =
          tildeAlpha (NamedTuple.ofFin args)}

/-- The set $H = \bigcup_{k \in \mathbb{N}} H^{(k)}$ of valid ground terms over `V`. -/
def validTermSet (V : Type*) [OrbitalSemilattice V] : Set (GroundTerm V) :=
  ⋃ k, validTermStage V k

section

variable {V : Type u} [OrbitalSemilattice V]

@[simp]
theorem validTermStage_zero : validTermStage V 0 = ∅ := by rfl

theorem validTermStage_succ (k : ℕ) :
    validTermStage V (k + 1) =
      validTermStage V k ∪
        {t | ∃ n v hv args, t = GroundTerm.app n v hv args ∧
          (∀ i, args i ∈ validTermStage V k) ∧ Function.Injective args ∧
          OrbitalSemilattice.rmul v (NamedTuple.partialId (Finset.range n)) =
            tildeAlpha (NamedTuple.ofFin args)} := by rfl

theorem validTermSet_def : validTermSet V = ⋃ k, validTermStage V k := by rfl

theorem mem_validTermSet_iff_exists {t : GroundTerm V} :
    t ∈ validTermSet V ↔ ∃ k, t ∈ validTermStage V k := by
  simp [validTermSet]

theorem validTermStage_subset_validTermSet (k : ℕ) : validTermStage V k ⊆ validTermSet V :=
  Set.subset_iUnion (validTermStage V) k

/-- The inductive stages $H^{(k)}$ are monotone in `k`. -/
theorem validTermStage_mono : Monotone (validTermStage V) :=
  monotone_nat_of_le_succ fun _ ↦ Set.subset_union_left

/-- Every constant ground term (arity `0`) belongs to $H^{(1)}$. -/
theorem app_zero_mem_validTermStage_one (v : V)
    (hv : OrbitalSemilattice.dom v = (Finset.range 1 : Set ℕ)) (args : Fin 0 → GroundTerm V) :
    GroundTerm.app 0 v hv args ∈ validTermStage V 1 := by
  refine Or.inr ⟨0, v, hv, args, rfl, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
  have hv_ne : v ≠ ⊥ := ne_bot_iff_dom_finite.2 (hv ▸ (Finset.range 1).finite_toSet)
  rw [Finset.range_zero, rmul_empty hv_ne, ofFin_zero, tildeAlpha_empty]

/-- The set $H$ of valid ground terms is nonempty (witnessed by the constant built from
$d_{00}$). -/
theorem validTermSet_nonempty : (validTermSet V).Nonempty := by
  have hdom : OrbitalSemilattice.dom (OrbitalSemilattice.diag 0 0 : V) =
      (Finset.range 1 : Set ℕ) := by
    rw [dom_diag_self]; ext x; simp
  exact ⟨GroundTerm.app 0 (OrbitalSemilattice.diag 0 0) hdom Fin.elim0,
    validTermStage_subset_validTermSet 1 (app_zero_mem_validTermStage_one _ hdom Fin.elim0)⟩

/-- Recursive characterization of valid ground terms $H$: an application term $vt_1\dots t_n$
belongs to $H$ iff $t_1, \dots, t_n \in H$ are pairwise distinct and
$v \cdot \pi_{\{x_1, \dots, x_n\}} = \tilde{\alpha}(\langle x_1 : t_1, \dots, x_n : t_n
\rangle)$. -/
theorem mem_validTermSet_iff {n : ℕ} {v : V}
    {hv : OrbitalSemilattice.dom v = (Finset.range (n + 1) : Set ℕ)}
    {args : Fin n → GroundTerm V} :
    GroundTerm.app n v hv args ∈ validTermSet V ↔
      (∀ i, args i ∈ validTermSet V) ∧ Function.Injective args ∧
      OrbitalSemilattice.rmul v (NamedTuple.partialId (Finset.range n)) =
        tildeAlpha (NamedTuple.ofFin args) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := mem_validTermSet_iff_exists.1 h
    induction k with
    | zero => exact hk.elim
    | succ k ih =>
      rcases hk with hk | ⟨_, _, _, _, heq, hargs, hinj, hrmul⟩
      · exact ih hk
      · cases heq
        exact ⟨fun i ↦ validTermStage_subset_validTermSet k (hargs i), hinj, hrmul⟩
  · rintro ⟨hargs, hinj, hrmul⟩
    choose k hk using fun i : Fin n ↦ mem_validTermSet_iff_exists.1 (hargs i)
    let K : ℕ := Finset.univ.sup k
    have hargsK : ∀ i : Fin n, args i ∈ validTermStage V K := fun i ↦
      validTermStage_mono (Finset.le_sup (f := k) (Finset.mem_univ i)) (hk i)
    exact validTermStage_subset_validTermSet (K + 1)
      (Or.inr ⟨n, v, hv, args, rfl, hargsK, hinj, hrmul⟩)

/-- The set $H$ of valid ground terms is subterm-closed. -/
theorem isSubtermClosed_validTermSet : IsSubtermClosed (validTermSet V) :=
  fun h i ↦ (mem_validTermSet_iff.1 h).1 i

/-! ### Domain, bijection-equivariance, and $\oplus$-additivity of $\tilde{\kappa}$ -/

/-- Upper bound for the domain of each factor in $\tilde{\kappa}(b)$:
$\mathrm{dom}(v \cdot (\eta_t^{-r} \circ b)) \subseteq \mathrm{def}(b)$. -/
theorem dom_rmul_head_rightInvComp_subset (b : NamedTuple (GroundTerm V)) (t : GroundTerm V) :
    OrbitalSemilattice.dom (OrbitalSemilattice.rmul t.head ((etaTuple t).rightInvComp b)) ⊆
      b.dom := by
  rw [dom_rmul _ t.head_ne_bot]
  calc
    ((etaTuple t).rightInvComp b).preimage (OrbitalSemilattice.dom t.head)
        ⊆ ((etaTuple t).rightInvComp b).dom := preimage_subset_dom _ _
    _ = b.preimage (etaTuple t).ran := dom_rightInvComp (etaTuple t) b
    _ ⊆ b.dom := preimage_subset_dom b _

/-- Lower membership for the domain of each factor in $\tilde{\kappa}(b)$: if $t \in b(x)$, then
$x \in \mathrm{dom}(v \cdot (\eta_t^{-r} \circ b))$. -/
theorem mem_dom_rmul_head_rightInvComp_of_mem {b : NamedTuple (GroundTerm V)}
    {x : ℕ} {t : GroundTerm V} (ht : t ∈ b.toPFun x) :
    x ∈ OrbitalSemilattice.dom
      (OrbitalSemilattice.rmul t.head ((etaTuple t).rightInvComp b)) := by
  rw [dom_rmul _ t.head_ne_bot, mem_preimage_iff]
  refine ⟨t.arity, ?_, ?_⟩
  · rw [t.head_dom, Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_self t.arity
  · exact (mem_toPFun_rightInvComp (etaTuple t) b x t.arity).2
      ⟨t, ht, arity_mem_rightInv_etaTuple_self t⟩

/-- Domain of $\tilde{\kappa}(b)$: if $b$ is a base tuple and $\tilde{\kappa}(b) \neq \bot$,
then $\mathrm{dom}(\tilde{\kappa}(b)) = \mathrm{def}(b)$. -/
theorem dom_tildeKappa {b : NamedTuple (GroundTerm V)} :
    IsBaseTuple b → tildeKappa b ≠ ⊥ → OrbitalSemilattice.dom (tildeKappa b) = b.dom := by
  intro _ hne
  rw [tildeKappa_def] at hne ⊢
  rw [dom_finset_inf b.ranFinset _ hne]
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_iUnion, mem_ranFinset] at hx
    obtain ⟨t, _, hxt⟩ := hx
    exact dom_rmul_head_rightInvComp_subset b t hxt
  · intro x hx
    obtain ⟨t, htx⟩ := mem_dom_iff.1 hx
    simp only [Set.mem_iUnion, mem_ranFinset]
    exact ⟨t, mem_ran_iff.2 ⟨x, htx⟩, mem_dom_rmul_head_rightInvComp_of_mem htx⟩

/-- Equivariance of $\tilde{\kappa}$ under variable bijections: if $b$ is a base tuple and
$\xi : X \twoheadrightarrow \mathrm{def}(b)$ is an injective transformation with range
$\mathrm{def}(b)$, then $\tilde{\kappa}(b \circ \xi) = \tilde{\kappa}(b) \cdot \xi$. -/
theorem tildeKappa_comp_bijection {b : NamedTuple (GroundTerm V)} {ξ : NamedTuple ℕ} :
    IsBaseTuple b → ξ.Injective → ξ.ran = b.dom →
    tildeKappa (b.comp ξ) = OrbitalSemilattice.rmul (tildeKappa b) ξ := by
  intro _ hξ hran
  have hran_comp : (b.comp ξ).ran = b.ran := by
    apply Set.Subset.antisymm (ran_comp_subset b ξ)
    intro t ht
    obtain ⟨y, hty⟩ := mem_ran_iff.1 ht
    obtain ⟨x, hxy⟩ := mem_ran_iff.1 (show y ∈ ξ.ran from hran ▸ mem_dom_iff.2 ⟨t, hty⟩)
    exact mem_ran_iff.2 ⟨x, (mem_toPFun_comp b ξ x t).2 ⟨y, hxy, hty⟩⟩
  have hranFin : (b.comp ξ).ranFinset = b.ranFinset := by ext t; simp [hran_comp]
  have hdom : ∀ t ∈ b.ranFinset,
      OrbitalSemilattice.dom (OrbitalSemilattice.rmul t.head ((etaTuple t).rightInvComp b)) ⊆
        ξ.ran :=
    fun t _ ↦ hran.symm ▸ dom_rmul_head_rightInvComp_subset b t
  calc
    tildeKappa (b.comp ξ)
        = b.ranFinset.inf (fun t ↦
            OrbitalSemilattice.rmul t.head ((etaTuple t).rightInvComp (b.comp ξ))) := by
          rw [tildeKappa_def, hranFin]
    _ = b.ranFinset.inf (fun t ↦
            OrbitalSemilattice.rmul
              (OrbitalSemilattice.rmul t.head ((etaTuple t).rightInvComp b)) ξ) :=
          Finset.inf_congr rfl fun t _ ↦ by rw [rmul_comp, rightInvComp_comp]
    _ = OrbitalSemilattice.rmul
          (b.ranFinset.inf (fun t ↦
            OrbitalSemilattice.rmul t.head ((etaTuple t).rightInvComp b))) ξ :=
          (finset_inf_rmul b.ranFinset _ hξ hdom).symm
    _ = OrbitalSemilattice.rmul (tildeKappa b) ξ := by rw [tildeKappa_def]

/-- Additivity of $\tilde{\kappa}$ under $\oplus$-decompositions of base tuples: if
$b = b_1 \oplus b_2$, then $\tilde{\kappa}(b) = \tilde{\kappa}(b_1) \wedge \tilde{\kappa}(b_2)$.
-/
theorem tildeKappa_of_isOplus {b b₁ b₂ : NamedTuple (GroundTerm V)}
    (hb : IsBaseTuple b) (hb₁ : IsBaseTuple b₁) (hb₂ : IsBaseTuple b₂)
    (h : NamedTuple.IsOplus b b₁ b₂) :
    tildeKappa b = tildeKappa b₁ ⊓ tildeKappa b₂ := by
  classical
  obtain ⟨hle₁, hle₂, hran⟩ := isOplus_iff.1 h
  have hranFin : b.ranFinset = b₁.ranFinset ∪ b₂.ranFinset := by ext t; simp [hran]
  rw [tildeKappa_def, tildeKappa_def, tildeKappa_def, hranFin, Finset.inf_union]
  congr 1
  · exact Finset.inf_congr rfl fun t ht ↦ by
      rw [rightInvComp_etaTuple_eq_of_le hb.1 hb₁.2 hle₁ ((mem_ranFinset b₁ t).1 ht)]
  · exact Finset.inf_congr rfl fun t ht ↦ by
      rw [rightInvComp_etaTuple_eq_of_le hb.1 hb₂.2 hle₂ ((mem_ranFinset b₂ t).1 ht)]

/-! ### Independence of $\tilde{\alpha}$ from the choice of base tuple -/

/-- The pre-labeling $\tilde{\alpha}(t)$ is independent of the chosen base tuple: for every
base tuple `b` with $\mathrm{rng}(b) = \mathrm{rng}(t)^\downarrow$,
$\tilde{\alpha}(t) = \tilde{\kappa}(b) \cdot (b^{-1} \circ t)$. -/
theorem tildeAlpha_eq_of_ran_eq {t b : NamedTuple (GroundTerm V)}
    (hb : IsBaseTuple b) (hran : b.ran = subtermClosure t.ran) :
    tildeAlpha t = OrbitalSemilattice.rmul (tildeKappa b) (b.rightInvComp t) := by
  let bt : NamedTuple (GroundTerm V) := baseTupleOf t
  have hbt : IsBaseTuple bt := isBaseTuple_baseTupleOf t
  have heq_ran : b.ran = bt.ran := hran.trans (ran_baseTupleOf t).symm
  let ξ : NamedTuple ℕ := b.rightInvComp bt
  have hξ_inj : ξ.Injective := injective_rightInvComp hbt.1
  have hξ_ran : ξ.ran = b.dom := ran_rightInvComp_of_injective_eq_ran hb.1 heq_ran
  have hcomp_b : b.comp ξ = bt := comp_rightInvComp_of_ran_subset heq_ran.symm.subset
  have hcomp_ξ : ξ.comp (bt.rightInvComp t) = b.rightInvComp t :=
    rightInvComp_comp_rightInvComp hb.1 hbt.1 heq_ran.symm
  calc
    tildeAlpha t = OrbitalSemilattice.rmul (tildeKappa bt) (bt.rightInvComp t) := tildeAlpha_def t
    _ = OrbitalSemilattice.rmul (tildeKappa (b.comp ξ)) (bt.rightInvComp t) := by rw [hcomp_b]
    _ = OrbitalSemilattice.rmul (OrbitalSemilattice.rmul (tildeKappa b) ξ)
          (bt.rightInvComp t) := by rw [tildeKappa_comp_bijection hb hξ_inj hξ_ran]
    _ = OrbitalSemilattice.rmul (tildeKappa b) (ξ.comp (bt.rightInvComp t)) := rmul_comp _ _ _
    _ = OrbitalSemilattice.rmul (tildeKappa b) (b.rightInvComp t) := by rw [hcomp_ξ]

end

end Papers.arxiv_2206_07790
