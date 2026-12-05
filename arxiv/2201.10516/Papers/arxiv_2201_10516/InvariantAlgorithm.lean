module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João Araújo, Choiwah Chow, Mikoláš Janota,
   "Boosting Isomorphic Model Filtering with Invariants", arXiv:2201.10516,
   https://arxiv.org/abs/2201.10516. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Lex
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2201_10516.RandomInvariants

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Sym.NatCard

/-!
# The Invariant Algorithm, Parallel Block Filtering, and Vector Count Bounds

Formalization of Section 5 (`sec:algorithm`) and the Section 6 comparison-count observation
(`main.tex:608`) of Araújo, Chow, and Janota, *Boosting Isomorphic Model Filtering with
Invariants* (`arXiv:2201.10516`).

## Main definitions

- `Papers.arxiv_2201_10516.RandomInvSpec`: a random invariant specified by an `ExprTree`
  over `Fin numVars` together with its distinguished base variable.
- `Papers.arxiv_2201_10516.combinedElementVector` and
  `Papers.arxiv_2201_10516.combinedModelVector`: concatenated per-element invariant vector
  and lexicographically sorted model invariant vector (`main.tex:477-482`).
- `Papers.arxiv_2201_10516.IsCompleteIsoFilter` and
  `Papers.arxiv_2201_10516.isoFilterWithCount`: specification and instrumented reference
  implementation of within-block isomorphism filtering.
- `Papers.arxiv_2201_10516.sortedListsEquivSym`: canonical bijection between sorted lists
  of length `n` and `Sym α n`.

## Main results

- `Papers.arxiv_2201_10516.combinedModelVector_eq_of_equiv` and
  `Papers.arxiv_2201_10516.not_iso_of_combinedModelVector_ne`: soundness of the combined
  lexicographically sorted invariant vector (`main.tex:479-485`).
- `Papers.arxiv_2201_10516.parallelFilter_sound` and
  `Papers.arxiv_2201_10516.parallelFilter_models_sound`: soundness and exactness of
  independent/parallel block-wise isomorphism filtering (`main.tex:135-137, 484-489`).
- `Papers.arxiv_2201_10516.isoFilterWithCount_worst_case` and
  `Papers.arxiv_2201_10516.isoFilterWithCount_best_case`: worst-case $\binom{m}{2}$
  (`main.tex:427-428`) and single-class best-case $m - 1$ (`main.tex:608`) comparison counts.
- `Papers.arxiv_2201_10516.card_unsortedInvariantVectors`,
  `Papers.arxiv_2201_10516.card_unsortedInvariantVectors_single`,
  `Papers.arxiv_2201_10516.card_sortedInvariantVectors`,
  `Papers.arxiv_2201_10516.card_sortedInvariantMultisets`,
  `Papers.arxiv_2201_10516.card_sortedInvariantVectors_le_prod_pow`, and
  `Papers.arxiv_2201_10516.sortedInvariantVectors_lt_unsorted_two_two`: exact counts for
  Equation (3) (`eq:max:invariants`, `main.tex:491-496`), distinguishing unsorted tables
  ($\prod_{i=1}^k m_i^n$) from lexicographically sorted model keys
  ($\binom{\prod_{i=1}^k m_i + n - 1}{n}$).
-/

public section

namespace Papers.arxiv_2201_10516

universe u v w

open FirstOrder FirstOrder.Language

section CombinedInvariantVector

/-- Specification of a single random invariant (`main.tex:411-423`): an expression tree over
`Fin numVars` together with a chosen base variable `baseVar`. -/
@[ext]
structure RandomInvSpec (L : Language.{u, v}) : Type max u v where
  /-- Number of variables in the expression tree. -/
  numVars : ℕ
  /-- The atomic first-order expression tree. -/
  tree : ExprTree L (Fin numVars)
  /-- The distinguished base variable fixed during solution counting. -/
  baseVar : Fin numVars

/-- Evaluate a `RandomInvSpec` at an element `x` of an `L`-structure `M`. -/
noncomputable def RandomInvSpec.eval {L : Language.{u, v}} {M : Type*} [L.Structure M]
    (spec : RandomInvSpec L) (x : M) : ℕ :=
  exprSolutionCount spec.tree spec.baseVar x

/-- Pointwise isomorphism invariance of `RandomInvSpec.eval`. -/
theorem RandomInvSpec.eval_map {L : Language.{u, v}} {A B : Type*}
    [L.Structure A] [L.Structure B] (f : A ≃[L] B) (spec : RandomInvSpec L) (x : A) :
    spec.eval (f x) = spec.eval x :=
  exprSolutionCount_map f spec.tree spec.baseVar x

private theorem list_flatMap_length_const {α : Type*} (l : List α) (k : ℕ) (f : α → List ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = k * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a List.mem_cons_self, ih (fun b hb ↦ hf b (List.mem_cons_of_mem a hb))]
    rw [Nat.mul_succ, Nat.add_comm]

variable {L : Language.{u, v}} {M A B : Type*} [L.Structure M] [L.Structure A] [L.Structure B]

/-- Combined invariant vector of an element `x ∈ M` (`main.tex:477-488`), concatenating the
basic invariant vectors across all listed unary operations (`us`), binary operations (`bs`),
binary relations (`rs`), ternary operations (`ts`), and selected random invariants (`rands`). -/
noncomputable def combinedElementVector [Finite M]
    (us : List (L.Functions 1)) (bs : List (L.Functions 2))
    (rs : List (L.Relations 2)) (ts : List (L.Functions 3))
    (rands : List (RandomInvSpec L)) (x : M) : List ℕ :=
  (us.flatMap fun g ↦ unaryBasicVector g x) ++
    (bs.flatMap fun b ↦ binaryBasicVector b x) ++
    (rs.flatMap fun r ↦ relationBasicVector r x) ++
    (ts.flatMap fun t ↦ ternaryBasicVector t x) ++
    (rands.map fun s ↦ s.eval x)

/-- Length of `combinedElementVector` depends only on the signature lists and random invariants,
not on the element `x` or the structure `M`. -/
theorem combinedElementVector_length [Finite M]
    (us : List (L.Functions 1)) (bs : List (L.Functions 2))
    (rs : List (L.Relations 2)) (ts : List (L.Functions 3))
    (rands : List (RandomInvSpec L)) (x : M) :
    (combinedElementVector us bs rs ts rands x).length =
      4 * us.length + 10 * bs.length + 4 * rs.length + ts.length + rands.length := by
  unfold combinedElementVector
  simp only [List.length_append, List.length_map]
  rw [list_flatMap_length_const us 4 _ (fun g _ ↦ unaryBasicVector_length g x),
    list_flatMap_length_const bs 10 _ (fun b _ ↦ binaryBasicVector_length b x),
    list_flatMap_length_const rs 4 _ (fun r _ ↦ relationBasicVector_length r x),
    list_flatMap_length_const ts 1 _ (fun t _ ↦ ternaryBasicVector_length t x),
    Nat.one_mul]

/-- Pointwise isomorphism invariance of `combinedElementVector`. -/
theorem combinedElementVector_map [Finite A] [Finite B] (f : A ≃[L] B)
    (us : List (L.Functions 1)) (bs : List (L.Functions 2))
    (rs : List (L.Relations 2)) (ts : List (L.Functions 3))
    (rands : List (RandomInvSpec L)) (x : A) :
    combinedElementVector us bs rs ts rands (f x) =
      combinedElementVector us bs rs ts rands x := by
  unfold combinedElementVector
  have hu : (us.flatMap fun g ↦ unaryBasicVector g (f x)) =
      (us.flatMap fun g ↦ unaryBasicVector g x) := by
    congr 1
    funext g
    exact unaryBasicVector_map f g x
  have hb : (bs.flatMap fun b ↦ binaryBasicVector b (f x)) =
      (bs.flatMap fun b ↦ binaryBasicVector b x) := by
    congr 1
    funext b
    exact binaryBasicVector_map f b x
  have hr : (rs.flatMap fun r ↦ relationBasicVector r (f x)) =
      (rs.flatMap fun r ↦ relationBasicVector r x) := by
    congr 1
    funext r
    exact relationBasicVector_map f r x
  have ht : (ts.flatMap fun t ↦ ternaryBasicVector t (f x)) =
      (ts.flatMap fun t ↦ ternaryBasicVector t x) := by
    congr 1
    funext t
    exact ternaryBasicVector_map f t x
  have hrand : (rands.map fun s ↦ s.eval (f x)) = (rands.map fun s ↦ s.eval x) := by
    congr 1
    funext s
    exact s.eval_map f x
  rw [hu, hb, hr, ht, hrand]

/-- Lexicographically sorted combined invariant vector of a finite `L`-structure `M`
(`main.tex:482-488`), using `List.instLinearOrder` (lexicographic order on `List ℕ`). -/
noncomputable def combinedModelVector [Fintype M]
    (us : List (L.Functions 1)) (bs : List (L.Functions 2))
    (rs : List (L.Relations 2)) (ts : List (L.Functions 3))
    (rands : List (RandomInvSpec L)) : List (List ℕ) :=
  sortedInvariantVector (combinedElementVector (M := M) us bs rs ts rands)

/-- Membership characterization for `combinedModelVector`: a vector `v` occurs in
`combinedModelVector` iff it is the `combinedElementVector` of some element `x : M`. -/
theorem mem_combinedModelVector [Fintype M]
    (us : List (L.Functions 1)) (bs : List (L.Functions 2))
    (rs : List (L.Relations 2)) (ts : List (L.Functions 3))
    (rands : List (RandomInvSpec L)) {v : List ℕ} :
    v ∈ combinedModelVector (M := M) us bs rs ts rands ↔
      ∃ x : M, combinedElementVector us bs rs ts rands x = v :=
  mem_sortedInvariantVector _

/-- Entry `4 * us.length + 4` of `combinedElementVector` when `bs = b :: bs'` equals
`invB5 b x` (the idempotency bit of the first binary operation). -/
theorem combinedElementVector_first_invB5 [Finite M]
    (us : List (L.Functions 1)) (b : L.Functions 2) (bs' : List (L.Functions 2))
    (rs : List (L.Relations 2)) (ts : List (L.Functions 3))
    (rands : List (RandomInvSpec L)) (x : M) :
    (combinedElementVector us (b :: bs') rs ts rands x)[4 * us.length + 4]? =
      some (invB5 b x) := by
  unfold combinedElementVector
  have hu : (us.flatMap fun g ↦ unaryBasicVector g x).length = 4 * us.length :=
    list_flatMap_length_const us 4 _ (fun g _ ↦ unaryBasicVector_length g x)
  have hb : (binaryBasicVector b x).length = 10 := binaryBasicVector_length b x
  simp only [List.append_assoc, List.flatMap_cons]
  rw [List.getElem?_append_right (by omega), hu, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]
  exact binaryBasicVector_getElem?_four b x

/-- **Section 5 Soundness Theorem** (`main.tex:480-482`): isomorphic finite models have
identical lexicographically sorted combined invariant vectors. -/
theorem combinedModelVector_eq_of_equiv [Fintype A] [Fintype B] (f : A ≃[L] B)
    (us : List (L.Functions 1)) (bs : List (L.Functions 2))
    (rs : List (L.Relations 2)) (ts : List (L.Functions 3))
    (rands : List (RandomInvSpec L)) :
    combinedModelVector (M := A) us bs rs ts rands =
      combinedModelVector (M := B) us bs rs ts rands :=
  sortedInvariantVector_eq_of_equiv f.toEquiv (combinedElementVector_map f us bs rs ts rands)

/-- Contrapositive separation guarantee (`main.tex:135, 194, 484`): finite models with distinct
combined invariant vectors cannot be isomorphic. -/
theorem not_iso_of_combinedModelVector_ne [Fintype A] [Fintype B]
    {us : List (L.Functions 1)} {bs : List (L.Functions 2)}
    {rs : List (L.Relations 2)} {ts : List (L.Functions 3)}
    {rands : List (RandomInvSpec L)}
    (hne : combinedModelVector (M := A) us bs rs ts rands ≠
      combinedModelVector (M := B) us bs rs ts rands) :
    IsEmpty (A ≃[L] B) :=
  ⟨fun f ↦ hne (combinedModelVector_eq_of_equiv f us bs rs ts rands)⟩

end CombinedInvariantVector

section ParallelBlockFiltering

/-- Predicate asserting that `R` is a complete irredundant set of isomorphism representatives
for a finite collection `B` of models under equivalence relation `Iso`. -/
structure IsCompleteIsoFilter {μ : Type*} (Iso : μ → μ → Prop) (B R : Finset μ) : Prop where
  /-- Every returned representative belongs to `B`. -/
  subset : R ⊆ B
  /-- Distinct returned representatives are non-isomorphic. -/
  pairwise_noniso : ∀ x ∈ R, ∀ y ∈ R, Iso x y → x = y
  /-- Every model in `B` is isomorphic to at least one representative in `R`. -/
  covers : ∀ a ∈ B, ∃ r ∈ R, Iso a r

/-- Cross-block non-isomorphism guarantee (`main.tex:135, 194, 484`): if `key` is invariant under
`Iso`, then models in distinct blocks cannot be isomorphic. -/
theorem not_iso_across_blocks {μ κ : Type*} [DecidableEq κ]
    {Iso : μ → μ → Prop} {key : μ → κ} (hKey : ∀ a b, Iso a b → key a = key b)
    {S : Finset μ} {k₁ k₂ : κ} {a b : μ}
    (ha : a ∈ blockOf key S k₁) (hb : b ∈ blockOf key S k₂) (hne : k₁ ≠ k₂) :
    ¬ Iso a b := by
  intro hiso
  rw [mem_blockOf] at ha hb
  exact hne (ha.2.symm.trans ((hKey a b hiso).trans hb.2))

/-- **Soundness of Block-Wise / Parallel Isomorphic Model Filtering** (`main.tex:135-137, 484`):
if each non-empty invariant block `blockOf key S k` is independently filtered to a complete
irredundant representative set `rep k`, then the union `R = ⋃ k, rep k` is a complete
irredundant representative set for the full collection `S`, with unique representative per model
and cardinality equal to the exact number of isomorphism classes in `S`. -/
theorem parallelFilter_sound {μ κ : Type*} [DecidableEq μ] [DecidableEq κ]
    {Iso : μ → μ → Prop} (hIso : Equivalence Iso)
    {key : μ → κ} (hKey : ∀ a b, Iso a b → key a = key b)
    (S : Finset μ) (rep : κ → Finset μ)
    (hrep : ∀ k ∈ S.image key, IsCompleteIsoFilter Iso (blockOf key S k) (rep k)) :
    let R := (S.image key).biUnion rep
    IsCompleteIsoFilter Iso S R ∧
      (∀ a ∈ S, ∃! r, r ∈ R ∧ Iso a r) ∧
      R.card = Nat.card ((Quotient.mk (⟨Iso, hIso⟩ : Setoid μ)) '' (S : Set μ)) := by
  classical
  set R := (S.image key).biUnion rep
  have hsub : R ⊆ S := by
    intro r hr
    rcases Finset.mem_biUnion.mp hr with ⟨k, hk, hrk⟩
    exact (mem_blockOf.mp ((hrep k hk).subset hrk)).1
  have hpair : ∀ x ∈ R, ∀ y ∈ R, Iso x y → x = y := by
    intro x hx y hy hiso
    rcases Finset.mem_biUnion.mp hx with ⟨kx, hkx, hxrep⟩
    rcases Finset.mem_biUnion.mp hy with ⟨ky, hky, hyrep⟩
    have hxB : x ∈ blockOf key S kx := (hrep kx hkx).subset hxrep
    have hyB : y ∈ blockOf key S ky := (hrep ky hky).subset hyrep
    have hkEq : kx = ky := by
      by_contra hne
      exact not_iso_across_blocks hKey hxB hyB hne hiso
    subst hkEq
    exact (hrep kx hkx).pairwise_noniso x hxrep y hyrep hiso
  have hcov : ∀ a ∈ S, ∃ r ∈ R, Iso a r := by
    intro a ha
    have hka : key a ∈ S.image key := Finset.mem_image_of_mem key ha
    have haB : a ∈ blockOf key S (key a) := mem_blockOf.mpr ⟨ha, rfl⟩
    obtain ⟨r, hr, hiso⟩ := (hrep (key a) hka).covers a haB
    exact ⟨r, Finset.mem_biUnion.mpr ⟨key a, hka, hr⟩, hiso⟩
  have hfilt : IsCompleteIsoFilter Iso S R := ⟨hsub, hpair, hcov⟩
  have huniq : ∀ a ∈ S, ∃! r, r ∈ R ∧ Iso a r := by
    intro a ha
    obtain ⟨r, hr, hiso⟩ := hcov a ha
    refine ⟨r, ⟨hr, hiso⟩, ?_⟩
    rintro r' ⟨hr', hiso'⟩
    exact hpair r' hr' r hr (hIso.trans (hIso.symm hiso') hiso)
  let s : Setoid μ := ⟨Iso, hIso⟩
  have hq_img : (Quotient.mk s) '' (R : Set μ) = (Quotient.mk s) '' (S : Set μ) := by
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, hsub hr, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨r, hr, hiso⟩ := hcov a ha
      exact ⟨r, hr, Quotient.sound (hIso.symm hiso)⟩
  have hq_inj : Set.InjOn (Quotient.mk s) (R : Set μ) := by
    intro x hx y hy hq
    exact hpair x hx y hy (Quotient.exact hq)
  have hcard : R.card = Nat.card ((Quotient.mk s) '' (S : Set μ)) := by
    rw [← hq_img, Nat.card_image_of_injOn hq_inj, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact ⟨hfilt, huniq, hcard⟩

/-- Isomorphism relation on an indexed family of `L`-structures. -/
def StructIso (L : Language.{u, v}) {ι : Type*} (Ms : ι → Type w)
    [∀ i, L.Structure (Ms i)] (i j : ι) : Prop :=
  Nonempty (Ms i ≃[L] Ms j)

/-- Constructor for `StructIso` from an explicit `L`-structure isomorphism. -/
theorem structIso_of_equiv {L : Language.{u, v}} {ι : Type*} {Ms : ι → Type w}
    [∀ i, L.Structure (Ms i)] {i j : ι} (f : Ms i ≃[L] Ms j) : StructIso L Ms i j :=
  ⟨f⟩

/-- `StructIso` is an equivalence relation on any indexed family of `L`-structures. -/
theorem structIso_equivalence (L : Language.{u, v}) {ι : Type*} (Ms : ι → Type w)
    [∀ i, L.Structure (Ms i)] : Equivalence (StructIso L Ms) where
  refl _ := ⟨FirstOrder.Language.Equiv.refl L _⟩
  symm := fun ⟨f⟩ ↦ ⟨f.symm⟩
  trans := fun ⟨f⟩ ⟨g⟩ ↦ ⟨g.comp f⟩

/-- Instantiation of `parallelFilter_sound` directly to finite `L`-structures partitioned by
`combinedModelVector` (`main.tex:484-489`). -/
theorem parallelFilter_models_sound {L : Language.{u, v}} {ι : Type*} [DecidableEq ι]
    (Ms : ι → Type w) [∀ i, L.Structure (Ms i)] [∀ i, Fintype (Ms i)]
    (us : List (L.Functions 1)) (bs : List (L.Functions 2))
    (rs : List (L.Relations 2)) (ts : List (L.Functions 3))
    (rands : List (RandomInvSpec L))
    (S : Finset ι) (rep : List (List ℕ) → Finset ι)
    (hrep : ∀ k ∈ S.image (fun i ↦ combinedModelVector (M := Ms i) us bs rs ts rands),
      IsCompleteIsoFilter (StructIso L Ms)
        (blockOf (fun i ↦ combinedModelVector (M := Ms i) us bs rs ts rands) S k) (rep k)) :
    let key : ι → List (List ℕ) := fun i ↦ combinedModelVector (M := Ms i) us bs rs ts rands
    let R := (S.image key).biUnion rep
    IsCompleteIsoFilter (StructIso L Ms) S R ∧
      (∀ a ∈ S, ∃! r, r ∈ R ∧ StructIso L Ms a r) ∧
      R.card =
        Nat.card ((Quotient.mk (⟨StructIso L Ms, structIso_equivalence L Ms⟩)) '' (S : Set ι)) :=
  parallelFilter_sound (structIso_equivalence L Ms)
    (fun _ _ ⟨f⟩ ↦ combinedModelVector_eq_of_equiv f us bs rs ts rands) S rep hrep

end ParallelBlockFiltering

section SequentialFilterComplexity

/-- Check whether `x` is isomorphic (according to `isoDec`) to any representative in `reps`,
returning `(found, comparisonsUsed)`. -/
def checkAgainstReps {μ : Type*} (isoDec : μ → μ → Bool) (x : μ) : List μ → Bool × ℕ
  | [] => (false, 0)
  | r :: rs =>
    if isoDec x r then (true, 1)
    else
      let res := checkAgainstReps isoDec x rs
      (res.1, res.2 + 1)

private theorem checkAgainstReps_spec {μ : Type*} (isoDec : μ → μ → Bool) (x : μ) (reps : List μ) :
    let res := checkAgainstReps isoDec x reps
    (res.1 = true ↔ ∃ r ∈ reps, isoDec x r = true) ∧ res.2 ≤ reps.length := by
  induction reps with
  | nil => simp [checkAgainstReps]
  | cons r rs ih =>
    unfold checkAgainstReps
    by_cases hxr : isoDec x r = true
    · simp only [hxr, ↓reduceIte, List.length_cons]
      refine ⟨⟨fun _ ↦ ⟨r, List.mem_cons_self, hxr⟩, fun _ ↦ trivial⟩,
        Nat.succ_le_succ (Nat.zero_le _)⟩
    · simp only [Bool.not_eq_true] at hxr
      simp only [hxr, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨?_, Nat.succ_le_succ ih.2⟩
      rw [ih.1]
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨y, List.mem_cons_of_mem r hy, hxy⟩
      · rintro ⟨y, hy, hxy⟩
        rcases List.mem_cons.mp hy with rfl | hys
        · simp [hxr] at hxy
        · exact ⟨y, hys, hxy⟩

private def isoFilterStep {μ : Type*} (isoDec : μ → μ → Bool)
    (acc : List μ × ℕ) (x : μ) : List μ × ℕ :=
  let chk := checkAgainstReps isoDec x acc.1
  if chk.1 then (acc.1, acc.2 + chk.2)
  else (acc.1 ++ [x], acc.2 + chk.2)

/-- Instrumented sequential isomorphism filter on a block `xs`, returning `(representatives,
comparisonsUsed)`. -/
def isoFilterWithCount {μ : Type*} (isoDec : μ → μ → Bool) (xs : List μ) : List μ × ℕ :=
  xs.foldl (isoFilterStep isoDec) ([], 0)

private theorem isoFilterWithCount_aux {μ : Type*}
    {Iso : μ → μ → Prop} (hIso : Equivalence Iso)
    (isoDec : μ → μ → Bool) (hDec : ∀ a b, isoDec a b = true ↔ Iso a b)
    (xs reps₀ : List μ) (cmp₀ : ℕ)
    (hpair₀ : ∀ a ∈ reps₀, ∀ b ∈ reps₀, Iso a b → a = b) :
    let res := xs.foldl (isoFilterStep isoDec) (reps₀, cmp₀)
    (∀ a ∈ res.1, a ∈ reps₀ ∨ a ∈ xs) ∧
      (∀ a ∈ reps₀, a ∈ res.1) ∧
      (∀ a ∈ res.1, ∀ b ∈ res.1, Iso a b → a = b) ∧
      (∀ x ∈ xs, ∃ r ∈ res.1, Iso x r) ∧
      res.1.length ≤ reps₀.length + xs.length ∧
      res.2 ≤ cmp₀ + reps₀.length * xs.length + Nat.choose xs.length 2 := by
  induction xs generalizing reps₀ cmp₀ with
  | nil =>
    refine ⟨fun a ha ↦ Or.inl ha, fun _ ha ↦ ha, hpair₀, fun _ hx ↦ (List.not_mem_nil hx).elim,
      Nat.le_refl _, by simp⟩
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hchk := checkAgainstReps_spec isoDec x reps₀
    by_cases hfound : (checkAgainstReps isoDec x reps₀).1 = true
    · have hstepEq : isoFilterStep isoDec (reps₀, cmp₀) x =
          (reps₀, cmp₀ + (checkAgainstReps isoDec x reps₀).2) := by
        simp [isoFilterStep, hfound]
      rw [hstepEq]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih reps₀ (cmp₀ + (checkAgainstReps isoDec x reps₀).2) hpair₀
      obtain ⟨r₀, hr₀, hxr₀⟩ := hchk.1.mp hfound
      have hle_choose : Nat.choose (xs.length + 1) 2 = Nat.choose xs.length 2 + xs.length := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      refine ⟨fun a ha ↦ (h1 a ha).imp id (fun h ↦ List.mem_cons_of_mem x h), h2, h3, ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · exact ⟨r₀, h2 r₀ hr₀, (hDec y r₀).mp hxr₀⟩
        · exact h4 y hys
      · simp only [List.length_cons]
        omega
      · simp only [List.length_cons]
        have hstep : (checkAgainstReps isoDec x reps₀).2 ≤ reps₀.length := hchk.2
        have hmul : reps₀.length * (xs.length + 1) = reps₀.length * xs.length + reps₀.length :=
          Nat.mul_succ reps₀.length xs.length
        omega
    · simp only [Bool.not_eq_true] at hfound
      have hstepEq : isoFilterStep isoDec (reps₀, cmp₀) x =
          (reps₀ ++ [x], cmp₀ + (checkAgainstReps isoDec x reps₀).2) := by
        simp [isoFilterStep, hfound]
      rw [hstepEq]
      have hno : ∀ r ∈ reps₀, ¬ Iso x r := by
        intro r hr hiso
        have ht : (checkAgainstReps isoDec x reps₀).1 = true :=
          hchk.1.mpr ⟨r, hr, (hDec x r).mpr hiso⟩
        rw [hfound] at ht
        exact Bool.noConfusion ht
      have hpair' : ∀ a ∈ reps₀ ++ [x], ∀ b ∈ reps₀ ++ [x], Iso a b → a = b := by
        intro a ha b hb hiso
        simp only [List.mem_append, List.mem_singleton] at ha hb
        rcases ha with ha | rfl <;> rcases hb with hb | rfl
        · exact hpair₀ a ha b hb hiso
        · exact absurd (hIso.symm hiso) (hno a ha)
        · exact absurd hiso (hno b hb)
        · rfl
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih (reps₀ ++ [x]) (cmp₀ + (checkAgainstReps isoDec x reps₀).2) hpair'
      have hlen' : (reps₀ ++ [x]).length = reps₀.length + 1 := by simp
      have hle_choose : Nat.choose (xs.length + 1) 2 = Nat.choose xs.length 2 + xs.length := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
      refine ⟨?_, fun a ha ↦ h2 a (List.mem_append_left [x] ha), h3, ?_, ?_, ?_⟩
      · intro a ha
        rcases h1 a ha with ha' | haxs
        · simp only [List.mem_append, List.mem_singleton] at ha'
          rcases ha' with ha' | rfl
          · exact Or.inl ha'
          · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem x haxs)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · exact ⟨y, h2 y (List.mem_append_right reps₀ List.mem_cons_self), hIso.refl y⟩
        · exact h4 y hys
      · simp only [List.length_cons]
        rw [hlen'] at h5
        omega
      · simp only [List.length_cons]
        rw [hlen'] at h6
        have hstep : (checkAgainstReps isoDec x reps₀).2 ≤ reps₀.length := hchk.2
        have hmul1 : (reps₀.length + 1) * xs.length = reps₀.length * xs.length + xs.length :=
          Nat.succ_mul reps₀.length xs.length
        have hmul2 : reps₀.length * (xs.length + 1) = reps₀.length * xs.length + reps₀.length :=
          Nat.mul_succ reps₀.length xs.length
        omega

/-- Correctness and worst-case comparison bound $\binom{m}{2}$ (`main.tex:427-428`) of
`isoFilterWithCount` on a block of `m` models. -/
theorem isoFilterWithCount_worst_case {μ : Type*} [DecidableEq μ]
    {Iso : μ → μ → Prop} (hIso : Equivalence Iso)
    (isoDec : μ → μ → Bool) (hDec : ∀ a b, isoDec a b = true ↔ Iso a b)
    (xs : List μ) :
    let res := isoFilterWithCount isoDec xs
    IsCompleteIsoFilter Iso xs.toFinset res.1.toFinset ∧ res.2 ≤ Nat.choose xs.length 2 := by
  unfold isoFilterWithCount
  obtain ⟨h1, _, h3, h4, _, h6⟩ :=
    isoFilterWithCount_aux hIso isoDec hDec xs [] 0 (fun _ h ↦ (List.not_mem_nil h).elim)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    rw [List.mem_toFinset] at ha ⊢
    exact (h1 a ha).resolve_left (List.not_mem_nil)
  · intro a ha b hb hiso
    rw [List.mem_toFinset] at ha hb
    exact h3 a ha b hb hiso
  · intro a ha
    rw [List.mem_toFinset] at ha
    obtain ⟨r, hr, hiso⟩ := h4 a ha
    exact ⟨r, List.mem_toFinset.mpr hr, hiso⟩
  · simpa using h6

private theorem isoFilterWithCount_all_iso_aux {μ : Type*}
    (isoDec : μ → μ → Bool) (r₀ : μ) (xs : List μ) (cmp₀ : ℕ)
    (hall : ∀ x ∈ xs, isoDec x r₀ = true) :
    xs.foldl (isoFilterStep isoDec) ([r₀], cmp₀) = ([r₀], cmp₀ + xs.length) := by
  induction xs generalizing cmp₀ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hxr : isoDec x r₀ = true := hall x List.mem_cons_self
    have hstepEq : isoFilterStep isoDec ([r₀], cmp₀) x = ([r₀], cmp₀ + 1) := by
      simp [isoFilterStep, checkAgainstReps, hxr]
    rw [hstepEq, ih (cmp₀ + 1) (fun y hy ↦ hall y (List.mem_cons_of_mem x hy))]
    simp only [List.length_cons]
    congr 1
    omega

/-- Best-case comparison count (`main.tex:608`): when a non-empty block of `m` models contains
only a single isomorphism class (all models pairwise isomorphic), `isoFilterWithCount` keeps
exactly `1` representative and performs exactly `m - 1` isomorphism comparisons. -/
theorem isoFilterWithCount_best_case {μ : Type*}
    (isoDec : μ → μ → Bool) {xs : List μ} (hne : xs ≠ [])
    (hall : ∀ a ∈ xs, ∀ b ∈ xs, isoDec a b = true) :
    let res := isoFilterWithCount isoDec xs
    res.1.length = 1 ∧ res.2 = xs.length - 1 := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons x₀ xs =>
    unfold isoFilterWithCount
    simp only [List.foldl_cons]
    have hfirst : isoFilterStep isoDec ([], 0) x₀ = ([x₀], 0) := by
      simp [isoFilterStep, checkAgainstReps]
    rw [hfirst, isoFilterWithCount_all_iso_aux isoDec x₀ xs 0
      (fun y hy ↦ hall y (List.mem_cons_of_mem x₀ hy) x₀ List.mem_cons_self)]
    simp

end SequentialFilterComplexity

section MaxInvariantVectorCount

/-- **Equation (3) for unsorted invariant tables** (`eq:max:invariants`, `main.tex:491-496`):
for an algebra of order `n` and `k` invariants taking values in finite types `S i` of sizes
`m_i = Fintype.card (S i)`, the number of distinct unsorted invariant tables is
$\prod_{i=1}^k m_i^n$. -/
theorem card_unsortedInvariantVectors (n k : ℕ) (S : Fin k → Type*) [∀ i, Fintype (S i)] :
    Fintype.card (Fin n → ∀ i : Fin k, S i) = ∏ i : Fin k, (Fintype.card (S i)) ^ n := by
  rw [Fintype.card_fun, Fintype.card_pi, Fintype.card_fin, Finset.prod_pow]

/-- Single-invariant specialization of Equation (3) (`main.tex:493`): an invariant taking `m`
values on an order-`n` algebra gives `m ^ n` distinct unsorted invariant vectors. -/
theorem card_unsortedInvariantVectors_single (n : ℕ) (S₀ : Type*) [Fintype S₀] :
    Fintype.card (Fin n → S₀) = (Fintype.card S₀) ^ n := by
  rw [Fintype.card_fun, Fintype.card_fin]

/-- Canonical bijection between sorted lists of length `n` over a linearly ordered type `α` and
`Sym α n` (size-`n` multisets over `α`). -/
def sortedListsEquivSym {α : Type*} [LinearOrder α] (n : ℕ) :
    {l : List α // l.length = n ∧ l.Pairwise (· ≤ ·)} ≃ Sym α n where
  toFun x := ⟨(x.1 : Multiset α), by simpa using x.2.1⟩
  invFun s := ⟨s.val.sort (· ≤ ·), by simp, Multiset.pairwise_sort _ _⟩
  left_inv := by
    rintro ⟨l, hlen, hpair⟩
    ext1
    dsimp only
    have hperm : List.Perm ((l : Multiset α).sort (· ≤ ·)) l :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset α) (· ≤ ·))
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort (l : Multiset α) (· ≤ ·)) hpair
  right_inv := by
    rintro ⟨s, hs⟩
    ext1
    exact Multiset.sort_eq s (· ≤ ·)

/-- **Sharp sorted-key count for Equation (3)** (`main.tex:482, 491-496`): the exact number of
distinct sorted invariant vectors of length `n` over a linearly ordered key space `α` is
$\binom{|\alpha| + n - 1}{n}$. -/
theorem card_sortedInvariantVectors {α : Type*} [LinearOrder α] [Fintype α] (n : ℕ) :
    Nat.card {l : List α // l.length = n ∧ l.Pairwise (· ≤ ·)} =
      Nat.choose (Fintype.card α + n - 1) n := by
  rw [Nat.card_congr (sortedListsEquivSym n), Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card]

/-- Exact sorted-key count for `k` invariants taking values in finite types `S i` (modeled as
size-`n` multisets `Sym (∀ i : Fin k, S i) n`): $\binom{\prod_{i=1}^k m_i + n - 1}{n}$. -/
theorem card_sortedInvariantMultisets (n k : ℕ) (S : Fin k → Type*) [∀ i, Fintype (S i)] :
    Nat.card (Sym (∀ i : Fin k, S i) n) =
      Nat.choose ((∏ i : Fin k, Fintype.card (S i)) + n - 1) n := by
  rw [Sym.natCard_sym_eq_choose, Nat.card_eq_fintype_card, Fintype.card_pi]

private theorem surj_tuple_to_sym (α : Type*) (n : ℕ) :
    Function.Surjective (fun v : Fin n → α ↦
      (⟨(List.ofFn v : Multiset α), by simp⟩ : Sym α n)) := by
  rintro ⟨s, hs⟩
  induction s using Quot.inductionOn with
  | _ l =>
    have hlen : l.length = n := by simpa using hs
    refine ⟨fun i ↦ l[i.1]'(by omega), ?_⟩
    ext1
    apply congrArg (fun t : List α ↦ (t : Multiset α))
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp

/-- Equation (3) upper bound on sorted invariant vectors: for all `n, k` and finite ranges `S i`,
the number of distinct sorted invariant vectors is at most $\prod_{i=1}^k m_i^n$. -/
theorem card_sortedInvariantVectors_le_prod_pow (n k : ℕ) (S : Fin k → Type*)
    [∀ i, Fintype (S i)] :
    Nat.card (Sym (∀ i : Fin k, S i) n) ≤ ∏ i : Fin k, (Fintype.card (S i)) ^ n := by
  classical
  rw [Nat.card_eq_fintype_card, ← card_unsortedInvariantVectors n k S]
  exact Fintype.card_le_of_surjective _ (surj_tuple_to_sym (∀ i : Fin k, S i) n)

/-- Pure arithmetic form of the Equation (3) upper bound:
$\binom{M + n - 1}{n} \le M^n$ for all natural numbers `M` and `n`. -/
theorem choose_add_sub_one_le_pow (M n : ℕ) : Nat.choose (M + n - 1) n ≤ M ^ n := by
  classical
  have h : Fintype.card (Sym (Fin M) n) ≤ Fintype.card (Fin n → Fin M) :=
    Fintype.card_le_of_surjective _ (surj_tuple_to_sym (Fin M) n)
  rw [Sym.card_sym_eq_choose, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- Formalization Note (`main.tex:482, 492-496`): while there are `2^2 = 4` unsorted length-2
binary vectors (`[0,0], [0,1], [1,0], [1,1]`), lexicographic sorting (`main.tex:482`) identifies
`[0,1]` and `[1,0]`, yielding only `3 < 4` distinct sorted invariant vectors. -/
theorem sortedInvariantVectors_lt_unsorted_two_two :
    Nat.card {l : List (Fin 2) // l.length = 2 ∧ l.Pairwise (· ≤ ·)} = 3 ∧
      Fintype.card (Fin 2 → Fin 2) = 4 ∧
      Nat.card {l : List (Fin 2) // l.length = 2 ∧ l.Pairwise (· ≤ ·)} <
        Fintype.card (Fin 2 → Fin 2) := by
  rw [card_sortedInvariantVectors, Fintype.card_fun, Fintype.card_fin]
  decide

/-- General strict inequality for Equation (3): whenever `n ≥ 2` and `M ≥ 2`, the number of
distinct sorted invariant vectors $\binom{M + n - 1}{n}$ is strictly smaller than the unsorted
count $M^n$. -/
theorem choose_add_sub_one_lt_pow {M n : ℕ} (hM : 2 ≤ M) (hn : 2 ≤ n) :
    Nat.choose (M + n - 1) n < M ^ n := by
  classical
  let φ : (Fin n → Fin M) → Sym (Fin M) n :=
    fun v ↦ ⟨(List.ofFn v : Multiset (Fin M)), by simp⟩
  have hsurj : Function.Surjective φ := surj_tuple_to_sym (Fin M) n
  have hnotinj : ¬ Function.Injective φ := by
    intro hinj
    let a : Fin M := ⟨0, by omega⟩
    let b : Fin M := ⟨1, by omega⟩
    let v₁ : Fin n → Fin M := fun i ↦ if i.1 = 0 then a else if i.1 = 1 then b else a
    let v₂ : Fin n → Fin M := fun i ↦ if i.1 = 0 then b else if i.1 = 1 then a else a
    have hneq : v₁ ≠ v₂ := by
      intro heq
      have h0 : v₁ ⟨0, by omega⟩ = v₂ ⟨0, by omega⟩ := congrFun heq ⟨0, by omega⟩
      simp only [v₁, v₂, ↓reduceIte] at h0
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h0
      exact Nat.zero_ne_one hval
    have hφ : φ v₁ = φ v₂ := by
      ext1
      change (List.ofFn v₁ : Multiset (Fin M)) = (List.ofFn v₂ : Multiset (Fin M))
      let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
      have hcomp : v₁ ∘ sw = v₂ := by
        funext i
        change v₁ (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ i) = v₂ i
        by_cases hi0 : i = ⟨0, by omega⟩
        · subst hi0
          simp [v₁, v₂]
        · by_cases hi1 : i = ⟨1, by omega⟩
          · subst hi1
            simp [v₁, v₂]
          · rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
            have hne0 : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
            have hne1 : i.1 ≠ 1 := fun h ↦ hi1 (Fin.ext h)
            simp [v₁, v₂, hne0, hne1]
      have h1 : (List.ofFn v₁ : Multiset (Fin M)) = Finset.univ.val.map v₁ := by
        rw [List.ofFn_eq_map]
        rfl
      have h2 : (List.ofFn v₂ : Multiset (Fin M)) = Finset.univ.val.map v₂ := by
        rw [List.ofFn_eq_map]
        rfl
      rw [h1, h2, ← hcomp, ← Multiset.map_map, Multiset.map_univ_val_equiv sw]
    exact hneq (hinj hφ)
  have hlt : Fintype.card (Sym (Fin M) n) < Fintype.card (Fin n → Fin M) := by
    rcases lt_or_eq_of_le (Fintype.card_le_of_surjective φ hsurj) with hlt | heq
    · exact hlt
    · exact absurd ((Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, heq.symm⟩).1 hnotinj
  rw [Sym.card_sym_eq_choose, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hlt
  exact hlt

end MaxInvariantVectorCount

end Papers.arxiv_2201_10516
