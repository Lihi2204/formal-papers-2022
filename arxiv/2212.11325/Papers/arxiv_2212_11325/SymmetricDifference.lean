module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, "Bent functions and
   strongly regular graphs", arXiv:2212.11325 (v1), https://arxiv.org/abs/2212.11325v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.ExtremallyDisconnected
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.SymmDiff

/-!
# Symmetric Difference, the Boolean Power-Set Group, and Indexed Symmetric Differences

This module formalizes the set-theoretic and algebraic theory of symmetric differences from
Section 5 of Valentino Smaldore, *Bent functions and strongly regular graphs*
(`arXiv:2212.11325v1`), under standard Lean axioms. Using the canonical `Mathlib` Boolean-ring
carrier `AsBoolRing (Set X)` (whose addition is `symmDiff` and whose zero is `∅`) together with
`AddGroup.IsBooleanAddGroup` from `PaperLib`, it establishes the equivalent characterizations of
binary symmetric difference, proves that $\mathcal{P}(X)$ under symmetric difference is an
elementary abelian $2$-group (Boolean additive group) canonically isomorphic via indicator functions
to $(\mathbb{Z}_2)^X$, defines the set-collection $n$-ary symmetric difference
$\bigtriangleup \mathcal{M}$ via `Set.ncard`, defines finite indexed symmetric differences
$\bigtriangleup_{i \in I} \Omega_i$, provides computable membership decidability, and proves that
$\bigtriangleup_{i \in I} \Omega_i$ coincides with $\bigtriangleup \{\Omega_i \mid i \in I\}$
whenever $i \mapsto \Omega_i$ is injective on $I$.

## Main declarations

* `Papers.arxiv_2212_11325.set_symmDiff_eq_sdiff_union`,
  `Papers.arxiv_2212_11325.set_symmDiff_eq_union_sdiff_inter`: equivalent formulas
  $A \triangle B = (A \setminus B) \cup (B \setminus A) = (A \cup B) \setminus (A \cap B)$.
* `Papers.arxiv_2212_11325.asBoolRing_set_add_comm`,
  `Papers.arxiv_2212_11325.asBoolRing_set_add_assoc`,
  `Papers.arxiv_2212_11325.asBoolRing_set_add_zero`,
  `Papers.arxiv_2212_11325.asBoolRing_set_add_self`,
  `Papers.arxiv_2212_11325.isBooleanAddGroup_asBoolRing_set`,
* `Papers.arxiv_2212_11325.asBoolRingSetAddEquivPiZModTwo`: symmetric-difference group laws on
  `AsBoolRing (Set X)`, proof that `AsBoolRing (Set X)` is an elementary abelian $2$-group
  (`AddGroup.IsBooleanAddGroup`), and XOR indicator isomorphism
  `AsBoolRing (Set X) ≃+ (X → ZMod 2)`.
* `Papers.arxiv_2212_11325.narySymmDiff`,
  `Papers.arxiv_2212_11325.mem_narySymmDiff_iff_exists_ncard`,
  `Papers.arxiv_2212_11325.mem_narySymmDiff_iff_odd`: set-collection $n$-ary symmetric
  difference $\bigtriangleup \mathcal{M}$ and odd-multiplicity characterizations.
* `Papers.arxiv_2212_11325.indexedSymmDiff`,
  `Papers.arxiv_2212_11325.instDecidablePredMemIndexedSymmDiff`,
  `Papers.arxiv_2212_11325.indexedSymmDiff_eq_narySymmDiff_image`: finite indexed symmetric
  difference $\bigtriangleup_{i \in I} \Omega_i$, computable membership decidability, and
  agreement with $\bigtriangleup \{\Omega_i \mid i \in I\}$ under injectivity on $I$.

## Source correspondence

* `main.tex` lines 203–207: binary symmetric difference
  $A \triangle B$ and XOR correspondence (`set_symmDiff_eq_sdiff_union`,
  `set_symmDiff_eq_union_sdiff_inter`, `asBoolRingSetAddEquivPiZModTwo`).
* `main.tex` lines 208–225: elementary abelian $2$-group (Boolean
  group) structure on $\mathcal{P}(X)$ under symmetric difference (`asBoolRing_set_add_comm`,
  `asBoolRing_set_add_assoc`, `asBoolRing_set_add_zero`, `asBoolRing_set_add_self`,
  `isBooleanAddGroup_asBoolRing_set`, `asBoolRing_set_addOrderOf_eq_two`).
* `main.tex` lines 226–228: set-collection $n$-ary symmetric
  difference $\bigtriangleup \mathcal{M}$ and finite indexed symmetric difference
  $\bigtriangleup_{i \in I} \Omega_i$ (`narySymmDiff`, `indexedSymmDiff`,
  `indexedSymmDiff_eq_narySymmDiff_image`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_11325

section PowerSetBooleanGroup

open PaperLib

/-- Relative-complement union formula $A \triangle B = (A \setminus B) \cup (B \setminus A)$ for
the symmetric difference of two subsets of $X$. -/
theorem set_symmDiff_eq_sdiff_union {X : Type*} (A B : Set X) :
    symmDiff A B = (A \ B) ∪ (B \ A) :=
  Set.symmDiff_def A B

/-- Union-minus-intersection formula $A \triangle B = (A \cup B) \setminus (A \cap B)$ for the
symmetric difference of two subsets of $X$. -/
theorem set_symmDiff_eq_union_sdiff_inter {X : Type*} (A B : Set X) :
    symmDiff A B = (A ∪ B) \ (A ∩ B) :=
  symmDiff_eq_sup_sdiff_inf A B

/-- Symmetric difference on `AsBoolRing (Set X)` is commutative:
$A \triangle B = B \triangle A$. -/
theorem asBoolRing_set_add_comm {X : Type*} (A B : AsBoolRing (Set X)) : A + B = B + A :=
  ofBoolRing.injective (by simp [symmDiff_comm])

/-- Symmetric difference on `AsBoolRing (Set X)` is associative:
$(A \triangle B) \triangle C = A \triangle (B \triangle C)$. -/
theorem asBoolRing_set_add_assoc {X : Type*} (A B C : AsBoolRing (Set X)) :
    A + B + C = A + (B + C) :=
  ofBoolRing.injective (by simp [symmDiff_assoc])

/-- The empty set (`0 : AsBoolRing (Set X)`) is the right identity for symmetric difference:
$A \triangle \emptyset = A$. -/
theorem asBoolRing_set_add_zero {X : Type*} (A : AsBoolRing (Set X)) : A + 0 = A :=
  ofBoolRing.injective (by simp)

/-- The empty set (`0 : AsBoolRing (Set X)`) is the left identity for symmetric difference:
$\emptyset \triangle A = A$. -/
theorem asBoolRing_set_zero_add {X : Type*} (A : AsBoolRing (Set X)) : 0 + A = A :=
  ofBoolRing.injective (by simp)

/-- Every subset satisfies $A \triangle A = \emptyset$ in `AsBoolRing (Set X)`. -/
theorem asBoolRing_set_add_self {X : Type*} (A : AsBoolRing (Set X)) : A + A = 0 :=
  ofBoolRing.injective (by simp)

/-- The power set $\mathcal{P}(X)$ of any set $X$, equipped with symmetric difference via
`AsBoolRing (Set X)`, is an elementary abelian $2$-group (Boolean additive group). -/
theorem isBooleanAddGroup_asBoolRing_set (X : Type*) :
    AddGroup.IsBooleanAddGroup (AsBoolRing (Set X)) :=
  AddGroup.isBooleanAddGroup_iff_add_self_eq_zero.mpr asBoolRing_set_add_self

/-- Every nonempty subset $A \neq 0$ in `AsBoolRing (Set X)` has additive order $2$. -/
theorem asBoolRing_set_addOrderOf_eq_two {X : Type*} {A : AsBoolRing (Set X)} (hA : A ≠ 0) :
    addOrderOf A = 2 :=
  AddGroup.isBooleanAddGroup_iff_addOrderOf_eq_two.mp (isBooleanAddGroup_asBoolRing_set X) A hA

/-- Canonical additive group isomorphism `AsBoolRing (Set X) ≃+ (X → ZMod 2)` sending each subset
$A \subseteq X$ to its $\mathbb{Z}_2$-valued characteristic function, identifying symmetric
difference with pointwise XOR in $\mathbb{Z}_2$. -/
noncomputable def asBoolRingSetAddEquivPiZModTwo (X : Type*) :
    AsBoolRing (Set X) ≃+ (X → ZMod 2) := by
  classical
  exact
    { toFun := fun A x ↦ if x ∈ ofBoolRing A then 1 else 0
      invFun := fun f ↦ toBoolRing {x | f x = 1}
      left_inv := fun A ↦ ofBoolRing.injective (by
        ext x
        by_cases hx : x ∈ ofBoolRing A
        · simp [hx]
        · simp [hx, (by decide : (0 : ZMod 2) ≠ 1)])
      right_inv := fun f ↦ by
        ext x
        simp only [ofBoolRing_toBoolRing, Set.mem_ofPred_eq]
        rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (f x) with h | h
        · simp [h, (by decide : (0 : ZMod 2) ≠ 1)]
        · simp [h]
      map_add' := fun A B ↦ by
        ext x
        simp only [ofBoolRing_add, Set.mem_symmDiff, Pi.add_apply]
        by_cases hxA : x ∈ ofBoolRing A <;> by_cases hxB : x ∈ ofBoolRing B <;>
          simp [hxA, hxB, show (1 : ZMod 2) + 1 = 0 by decide] }

/-- Evaluation of `asBoolRingSetAddEquivPiZModTwo` at an element $x \in X$. -/
theorem asBoolRingSetAddEquivPiZModTwo_apply {X : Type*} (A : AsBoolRing (Set X)) (x : X)
    [Decidable (x ∈ ofBoolRing A)] :
    asBoolRingSetAddEquivPiZModTwo X A x = if x ∈ ofBoolRing A then 1 else 0 := by
  dsimp [asBoolRingSetAddEquivPiZModTwo]
  congr

/-- Inverse of `asBoolRingSetAddEquivPiZModTwo` sends $f : X \to \mathbb{Z}_2$ to $\{x \mid f(x) =
1\}$. -/
@[simp]
theorem asBoolRingSetAddEquivPiZModTwo_symm_apply {X : Type*} (f : X → ZMod 2) :
    (asBoolRingSetAddEquivPiZModTwo X).symm f = toBoolRing {x | f x = 1} := by rfl

end PowerSetBooleanGroup

section NaryAndIndexedSymmDiff

/-- The $n$-ary symmetric difference
$\bigtriangleup \mathcal{M} = \{a \in \bigcup \mathcal{M} \mid
\#\{A \in \mathcal{M} \mid a \in A\} = 2k + 1,\; k \in \mathbb{N}\}$
of a collection $\mathcal{M}$ of subsets of $X$. -/
noncomputable def narySymmDiff {X : Type*} (𝓜 : Set (Set X)) : Set X :=
  {a ∈ ⋃₀ 𝓜 | ∃ k : ℕ, {A ∈ 𝓜 | a ∈ A}.ncard = 2 * k + 1}

/-- Definitional expansion of `narySymmDiff`. -/
lemma narySymmDiff_def {X : Type*} (𝓜 : Set (Set X)) :
    narySymmDiff 𝓜 = {a ∈ ⋃₀ 𝓜 | ∃ k : ℕ, {A ∈ 𝓜 | a ∈ A}.ncard = 2 * k + 1} := by rfl

/-- Membership in `narySymmDiff 𝓜` is equivalent to belonging to $2k + 1$ members of
$\mathcal{M}$ for some $k \in \mathbb{N}$. -/
theorem mem_narySymmDiff_iff_exists_ncard {X : Type*} (𝓜 : Set (Set X)) (a : X) :
    a ∈ narySymmDiff 𝓜 ↔ ∃ k : ℕ, {A ∈ 𝓜 | a ∈ A}.ncard = 2 * k + 1 := by
  rw [narySymmDiff_def]
  constructor
  · exact And.right
  · rintro ⟨k, hk⟩
    have hne : {A ∈ 𝓜 | a ∈ A}.Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨A, hA𝓜, haA⟩ := hne
    exact ⟨Set.mem_sUnion.mpr ⟨A, hA𝓜, haA⟩, k, hk⟩

/-- An element belongs to `narySymmDiff 𝓜` if and only if the number of sets in $\mathcal{M}$
containing it is finite and odd (`Odd {A ∈ 𝓜 | a ∈ A}.ncard`). -/
theorem mem_narySymmDiff_iff_odd {X : Type*} (𝓜 : Set (Set X)) (a : X) :
    a ∈ narySymmDiff 𝓜 ↔ Odd {A ∈ 𝓜 | a ∈ A}.ncard :=
  mem_narySymmDiff_iff_exists_ncard 𝓜 a

/-- The $n$-ary symmetric difference of the empty collection is empty. -/
@[simp, grind =]
theorem narySymmDiff_empty (X : Type*) : narySymmDiff (∅ : Set (Set X)) = ∅ := by
  ext a
  simp [mem_narySymmDiff_iff_odd]

/-- The $n$-ary symmetric difference of a singleton collection $\{A\}$ is $A$. -/
@[simp, grind =]
theorem narySymmDiff_singleton {X : Type*} (A : Set X) :
    narySymmDiff ({A} : Set (Set X)) = A := by
  ext a
  rw [mem_narySymmDiff_iff_odd]
  by_cases ha : a ∈ A
  · have hset : {B ∈ ({A} : Set (Set X)) | a ∈ B} = {A} := by
      ext B; simp only [Set.mem_ofPred, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl; exact ha
    rw [hset]; simp [ha]
  · have hset : {B ∈ ({A} : Set (Set X)) | a ∈ B} = ∅ := by
      ext B; simp only [Set.mem_ofPred, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl; exact ha
    rw [hset]; simp [ha]

/-- For distinct subsets $A \neq B$, the $n$-ary symmetric difference of $\{A, B\}$ coincides with
the binary symmetric difference $A \triangle B$. -/
theorem narySymmDiff_pair {X : Type*} {A B : Set X} (hAB : A ≠ B) :
    narySymmDiff ({A, B} : Set (Set X)) = symmDiff A B := by
  ext a
  rw [mem_narySymmDiff_iff_odd, Set.mem_symmDiff]
  by_cases haA : a ∈ A <;> by_cases haB : a ∈ B
  · have hset : {C ∈ ({A, B} : Set (Set X)) | a ∈ C} = {A, B} := by
      ext C; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff,
        and_iff_left_iff_imp]
      rintro (rfl | rfl) <;> assumption
    rw [hset, Set.ncard_pair hAB]
    simp [haA, haB]
  · have hset : {C ∈ ({A, B} : Set (Set X)) | a ∈ C} = {A} := by
      ext C; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hC⟩
        · rfl
        · exact absurd hC haB
      · rintro rfl; exact ⟨Or.inl rfl, haA⟩
    rw [hset]; simp [haA, haB]
  · have hset : {C ∈ ({A, B} : Set (Set X)) | a ∈ C} = {B} := by
      ext C; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hC⟩
        · exact absurd hC haA
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, haB⟩
    rw [hset]; simp [haA, haB]
  · have hset : {C ∈ ({A, B} : Set (Set X)) | a ∈ C} = ∅ := by
      ext C; simp only [Set.mem_ofPred, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro (rfl | rfl) <;> assumption
    rw [hset]; simp [haA, haB]

/-- Finite indexed symmetric difference $\bigtriangleup_{i \in I} \Omega_i$ of a family of subsets
$\Omega : \iota \to \mathcal{P}(X)$ over a finite index set $I$, defined as the sum in the Boolean
ring `AsBoolRing (Set X)`. -/
def indexedSymmDiff {ι X : Type*} (I : Finset ι) (Ω : ι → Set X) : Set X :=
  ofBoolRing (∑ i ∈ I, toBoolRing (Ω i))

/-- Definitional expansion of `indexedSymmDiff`. -/
lemma indexedSymmDiff_def {ι X : Type*} (I : Finset ι) (Ω : ι → Set X) :
    indexedSymmDiff I Ω = ofBoolRing (∑ i ∈ I, toBoolRing (Ω i)) := by rfl

/-- The indexed symmetric difference over the empty index set is empty. -/
@[simp, grind =]
lemma indexedSymmDiff_empty {ι X : Type*} (Ω : ι → Set X) :
    indexedSymmDiff (∅ : Finset ι) Ω = ∅ := by
  simp [indexedSymmDiff_def]

/-- The indexed symmetric difference over a singleton index set $\{i\}$ is $\Omega_i$. -/
@[simp, grind =]
lemma indexedSymmDiff_singleton {ι X : Type*} (i : ι) (Ω : ι → Set X) :
    indexedSymmDiff ({i} : Finset ι) Ω = Ω i := by
  simp [indexedSymmDiff_def]

/-- Inserting a fresh index into `indexedSymmDiff` takes the binary symmetric difference with the
new subset. -/
theorem indexedSymmDiff_insert {ι X : Type*} [DecidableEq ι] {i : ι} {I : Finset ι}
    (hi : i ∉ I) (Ω : ι → Set X) :
    indexedSymmDiff (insert i I) Ω = symmDiff (Ω i) (indexedSymmDiff I Ω) := by
  simp [indexedSymmDiff_def, Finset.sum_insert hi]

/-- Splitting an indexed symmetric difference across a disjoint union of index sets. -/
theorem indexedSymmDiff_union_of_disjoint {ι X : Type*} [DecidableEq ι] {I J : Finset ι}
    (hIJ : Disjoint I J) (Ω : ι → Set X) :
    indexedSymmDiff (I ∪ J) Ω = symmDiff (indexedSymmDiff I Ω) (indexedSymmDiff J Ω) := by
  simp [indexedSymmDiff_def, Finset.sum_union hIJ]

/-- Odd-multiplicity characterization of `indexedSymmDiff`: an element $a \in X$ belongs to
$\bigtriangleup_{i \in I} \Omega_i$ if and only if the number of indices $i \in I$ with
$a \in \Omega_i$ is odd. -/
theorem mem_indexedSymmDiff_iff_odd {ι X : Type*} (I : Finset ι) (Ω : ι → Set X) (a : X)
    [DecidablePred fun i : ι ↦ a ∈ Ω i] :
    a ∈ indexedSymmDiff I Ω ↔ Odd (I.filter fun i ↦ a ∈ Ω i).card := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [indexedSymmDiff_insert hi, Set.mem_symmDiff, Finset.filter_insert]
    by_cases ha : a ∈ Ω i
    · have him : i ∉ s.filter (fun j ↦ a ∈ Ω j) := fun h ↦ hi (Finset.mem_filter.mp h).1
      simp only [ha, ↓reduceIte, true_and, not_true_eq_false, and_false, or_false,
        Finset.card_insert_of_notMem him, ih]
      exact ⟨fun hno ↦ (Nat.not_odd_iff_even.mp hno).add_one,
        fun ho ho' ↦ by obtain ⟨k, hk⟩ := ho; obtain ⟨m, hm⟩ := ho'; omega⟩
    · simp [ha, ih]

/-- Parity-witness characterization of `indexedSymmDiff` via `2 * k + 1`. -/
theorem mem_indexedSymmDiff_iff_exists_card {ι X : Type*} (I : Finset ι) (Ω : ι → Set X) (a : X)
    [DecidablePred fun i : ι ↦ a ∈ Ω i] :
    a ∈ indexedSymmDiff I Ω ↔ ∃ k : ℕ, (I.filter fun i ↦ a ∈ Ω i).card = 2 * k + 1 :=
  mem_indexedSymmDiff_iff_odd I Ω a

/-- Computable decidability of membership in `indexedSymmDiff I Ω` whenever membership in each
$\Omega_i$ is decidable. -/
instance instDecidablePredMemIndexedSymmDiff {ι X : Type*} (I : Finset ι) (Ω : ι → Set X)
    [∀ i, DecidablePred (· ∈ Ω i)] : DecidablePred (· ∈ indexedSymmDiff I Ω) :=
  fun a ↦ decidable_of_iff (Odd (I.filter fun i ↦ a ∈ Ω i).card)
    (mem_indexedSymmDiff_iff_odd I Ω a).symm

/-- Every element of $\bigtriangleup_{i \in I} \Omega_i$ belongs to $\bigcup_{i \in I} \Omega_i$. -/
theorem indexedSymmDiff_subset_iUnion {ι X : Type*} (I : Finset ι) (Ω : ι → Set X) :
    indexedSymmDiff I Ω ⊆ ⋃ i ∈ I, Ω i := by
  intro a ha
  classical
  obtain ⟨k, hk⟩ := (mem_indexedSymmDiff_iff_exists_card I Ω a).mp ha
  have hpos : 0 < (I.filter fun i ↦ a ∈ Ω i).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hi
  exact Set.mem_iUnion₂.mpr ⟨i, hi.1, hi.2⟩

/-- When $\Omega$ is injective on $I$, the indexed symmetric difference
$\bigtriangleup_{i \in I} \Omega_i$ coincides with the set-collection symmetric difference
$\bigtriangleup \{\Omega_i \mid i \in I\}$. -/
theorem indexedSymmDiff_eq_narySymmDiff_image {ι X : Type*} {I : Finset ι} {Ω : ι → Set X}
    (hInj : Set.InjOn Ω (I : Set ι)) :
    indexedSymmDiff I Ω = narySymmDiff (Ω '' (I : Set ι)) := by
  ext a
  classical
  rw [mem_indexedSymmDiff_iff_odd, mem_narySymmDiff_iff_odd]
  have hset : {A ∈ Ω '' (I : Set ι) | a ∈ A} =
      Ω '' ((I.filter fun i ↦ a ∈ Ω i : Finset ι) : Set ι) := by
    ext A
    simp only [Set.mem_ofPred, Set.mem_image, Finset.mem_coe, Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, haΩ⟩
      exact ⟨i, ⟨hi, haΩ⟩, rfl⟩
    · rintro ⟨i, ⟨hi, haΩ⟩, rfl⟩
      exact ⟨⟨i, hi, rfl⟩, haΩ⟩
  have hsub : ((I.filter fun i ↦ a ∈ Ω i : Finset ι) : Set ι) ⊆ (I : Set ι) :=
    Finset.coe_subset.mpr (Finset.filter_subset _ _)
  rw [hset, (hInj.mono hsub).ncard_image, Set.ncard_coe_finset]

end NaryAndIndexedSymmDiff

end Papers.arxiv_2212_11325
