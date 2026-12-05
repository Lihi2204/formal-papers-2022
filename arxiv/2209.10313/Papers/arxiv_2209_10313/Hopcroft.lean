module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans de Nivelle, Dina Muktubayeva,
   "Generating Tokenizers with Flat Automata", arXiv:2209.10313,
   https://arxiv.org/abs/2209.10313, DOI: https://doi.org/10.4204/EPTCS.370.5. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2209_10313.Determinization

/-!
# Hopcroft Partition Refinement for Flat Classifiers

This module formalizes the state-partition data structure and Hopcroft's partition-refinement
algorithm adapted to border-function classifiers from Section 7 (`State Minimization`,
Definitions `Def_min_data`, `Def_hopcroft_algorithm`, `Def_refine_sim`) of Hans de Nivelle and
Dina Muktubayeva, *Generating Tokenizers with Flat Automata* (`arXiv:2209.10313`, GandALF 2022).

## Main definitions

* `Classifier.backTrans`: back-transition set `B(s)` of states transitioning into `s`
  (`Def_hopcroft_algorithm`).
* `Classifier.StateEquiv`: Myhill–Nerode behavioral equivalence on states of a deterministic
  classifier (`i ≡ j` iff every word yields the same optional token classification).
* `Classifier.StatePartition`: state partition `(P_1, …, P_p)` with index map `indexOf`
  (`Def_min_data`) and `StatePartition.ofFun` for an arbitrary initialization function `f`.
* `Classifier.hopcroftPartition`: Hopcroft's partition-refinement algorithm adapted to
  border-function classifiers (`Def_hopcroft_algorithm`, `Def_refine_sim`).

## Main results

* `Classifier.stateEquiv_of_congruence`: `StateEquiv` is the coarsest transition- and
  token-respecting equivalence relation.
* `Classifier.hopcroftPartition_sameBlock_iff`: for any initialization function `f` whose fibers
  refine tokens and are refined by `StateEquiv`, `hopcroftPartition C f` computes the exact
  `StateEquiv` partition.
* `Classifier.isCongruence_hopcroftPartition`, `Classifier.hopcroftPartition_token_sameBlock_iff`:
  congruence and Strategy 1 (`f(r) = t_r`) specialization.
-/

namespace Papers.arxiv_2209_10313

namespace Classifier

public section

universe u v

variable {α : Type u} [LinearOrder α] [WellFoundedLT α] [Nonempty α] {T : Type v}

section BackTransAndEquiv

/-- The set of back-transitions `B(s) = { j | ∃ σ, φ_j^≤(σ) ≠ # ∧ j + φ_j^≤(σ) = s }`
(`Def_hopcroft_algorithm`). -/
noncomputable def backTrans (C : Classifier α T) (s : Fin C.size) : Finset (Fin C.size) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun j ↦ ∃ σ ∈ C.states[j.val].trans.dom, C.stepDet j σ = some s

/-- A state `j` lies in `B(s)` iff some symbol `σ ∈ Σ` takes `j` to `s` under `stepDet`. -/
theorem mem_backTrans_iff (C : Classifier α T) (s j : Fin C.size) :
    j ∈ C.backTrans s ↔ ∃ σ : α, C.stepDet j σ = some s := by
  classical
  simp only [backTrans, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨σ, _, hstep⟩
    exact ⟨σ, hstep⟩
  · rintro ⟨σ, hstep⟩
    refine ⟨C.states[j.val].trans.botBorder σ, C.states[j.val].trans.botBorder_mem_dom σ, ?_⟩
    obtain ⟨d, hd, hsum⟩ := (stepDet_eq_some_iff C j s σ).1 hstep
    have hev := C.states[j.val].trans.eval_eq_of_between le_rfl
      (C.states[j.val].trans.botBorder_le σ)
    rw [← hev] at hd
    exact (stepDet_eq_some_iff C j s _).2 ⟨d, hd, hsum⟩

/-- Behavioral (Myhill–Nerode) equivalence on states of a deterministic classifier: `i` and `j`
yield the same optional token classification on every word `w ∈ Σ*`. -/
def StateEquiv (C : Classifier α T) (i j : Fin C.size) : Prop :=
  ∀ w : List α, (C.runDet i w).map C.token = (C.runDet j w).map C.token

theorem stateEquiv_iff {C : Classifier α T} {i j : Fin C.size} :
    C.StateEquiv i j ↔ ∀ w : List α, (C.runDet i w).map C.token = (C.runDet j w).map C.token :=
  Iff.rfl

theorem StateEquiv.refl (C : Classifier α T) (i : Fin C.size) : C.StateEquiv i i :=
  fun _ ↦ rfl

theorem StateEquiv.symm {C : Classifier α T} {i j : Fin C.size} (h : C.StateEquiv i j) :
    C.StateEquiv j i :=
  fun w ↦ (h w).symm

theorem StateEquiv.trans {C : Classifier α T} {i j k : Fin C.size}
    (h₁ : C.StateEquiv i j) (h₂ : C.StateEquiv j k) : C.StateEquiv i k :=
  fun w ↦ (h₁ w).trans (h₂ w)

/-- Behaviorally equivalent states have the same token (`i ≡ j → t_i = t_j`). -/
theorem StateEquiv.token_eq {C : Classifier α T} {i j : Fin C.size} (h : C.StateEquiv i j) :
    C.token i = C.token j := by
  have h0 := h []
  rw [runDet_nil, runDet_nil] at h0
  exact Option.some_injective _ h0

/-- Behaviorally equivalent states have `StateEquiv`-related transitions on every symbol `σ`. -/
theorem StateEquiv.stepDet_rel {C : Classifier α T} {i j : Fin C.size}
    (h : C.StateEquiv i j) (σ : α) :
    Option.Rel C.StateEquiv (C.stepDet i σ) (C.stepDet j σ) := by
  have h1 := h [σ]
  rw [runDet_cons, runDet_cons] at h1
  cases hi : C.stepDet i σ with
  | none =>
    rw [hi, Option.bind_none] at h1
    cases hj : C.stepDet j σ with
    | none => exact Option.Rel.none
    | some j' =>
      rw [hj, Option.bind_some, runDet_nil] at h1
      simp at h1
  | some i' =>
    rw [hi, Option.bind_some, runDet_nil] at h1
    cases hj : C.stepDet j σ with
    | none =>
      rw [hj, Option.bind_none] at h1
      simp at h1
    | some j' =>
      refine Option.Rel.some fun u ↦ ?_
      have hu := h (σ :: u)
      rw [runDet_cons, runDet_cons, hi, hj, Option.bind_some, Option.bind_some] at hu
      exact hu

/-- Any equivalence/relation respecting tokens and transitions refines `StateEquiv`. -/
theorem stateEquiv_of_congruence {C : Classifier α T} (R : Fin C.size → Fin C.size → Prop)
    (htok : ∀ i j, R i j → C.token i = C.token j)
    (hstep : ∀ i j, R i j → ∀ σ, Option.Rel R (C.stepDet i σ) (C.stepDet j σ)) :
    ∀ i j, R i j → C.StateEquiv i j := by
  intro i j hij w
  induction w generalizing i j with
  | nil =>
    rw [runDet_nil, runDet_nil]
    exact congrArg some (htok i j hij)
  | cons σ u ih =>
    rw [runDet_cons, runDet_cons]
    have hrel := hstep i j hij σ
    cases hi : C.stepDet i σ <;> cases hj : C.stepDet j σ <;> simp only [hi, hj] at hrel
    · rfl
    · exact nomatch hrel
    · exact nomatch hrel
    · cases hrel with
      | some h' => exact ih _ _ h'

end BackTransAndEquiv

section Partitions

/-- A partition `(P_1, …, P_p)` of the state set `{0, …, ‖C‖ - 1}` into non-empty pairwise
disjoint blocks (`Def_min_data`). -/
structure StatePartition (C : Classifier α T) where
  /-- The array of non-empty pairwise disjoint state blocks `(P_1, …, P_p)`. -/
  blocks : List (Finset (Fin C.size))
  /-- Every block in the partition is non-empty. -/
  nonempty_blocks : ∀ B ∈ blocks, B.Nonempty
  /-- Distinct blocks are disjoint (`i ≠ j ⇒ P_i ∩ P_j = ∅`). -/
  pairwise_disjoint : blocks.Pairwise Disjoint
  /-- The union of all blocks covers all states of `C`. -/
  cover : ∀ q : Fin C.size, ∃ i : Fin blocks.length, q ∈ blocks[i.val]

namespace StatePartition

/-- Every partition of a classifier has at least one block. -/
theorem blocks_length_pos {C : Classifier α T} (P : StatePartition C) : 0 < P.blocks.length := by
  obtain ⟨i, _⟩ := P.cover C.start
  exact Nat.pos_of_ne_zero (fun h ↦ by have := i.isLt; omega)

/-- Distinct indices in a `StatePartition` have disjoint blocks. -/
theorem disjoint_blocks {C : Classifier α T} (P : StatePartition C)
    {i j : ℕ} (hi : i < P.blocks.length) (hj : j < P.blocks.length) (hne : i ≠ j) :
    Disjoint P.blocks[i] P.blocks[j] := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.1 P.pairwise_disjoint i j hi hj hlt
  · exact (List.pairwise_iff_getElem.1 P.pairwise_disjoint j i hj hi hgt).symm

/-- A state belongs to at most one block index. -/
theorem eq_of_mem_blocks {C : Classifier α T} (P : StatePartition C)
    {i j : Fin P.blocks.length} {q : Fin C.size}
    (hi : q ∈ P.blocks[i.val]) (hj : q ∈ P.blocks[j.val]) : i = j := by
  by_contra hne
  have hdisj := P.disjoint_blocks i.isLt j.isLt (fun h ↦ hne (Fin.ext h))
  exact Finset.disjoint_left.1 hdisj hi hj

/-- The number of blocks cannot exceed the number of states `‖C‖`. -/
theorem blocks_length_le {C : Classifier α T} (P : StatePartition C) :
    P.blocks.length ≤ C.size := by
  let rep : Fin P.blocks.length → Fin C.size := fun i ↦
    P.blocks[i.val].min' (P.nonempty_blocks _ (List.getElem_mem i.isLt))
  have hinj : Function.Injective rep := by
    intro i j hij
    have hi : rep i ∈ P.blocks[i.val] := Finset.min'_mem _ _
    have hj : rep i ∈ P.blocks[j.val] := hij ▸ Finset.min'_mem _ _
    exact P.eq_of_mem_blocks hi hj
  have hcard := Fintype.card_le_of_injective rep hinj
  simpa using hcard

/-- The index map `I` assigning each state to the index of its block (`Def_min_data`). -/
noncomputable def indexOf {C : Classifier α T} (P : StatePartition C) (q : Fin C.size) :
    Fin P.blocks.length :=
  Classical.choose (P.cover q)

/-- Every state belongs to its indexed block (`i ∈ P_{I_i}`, `Def_min_data`). -/
theorem mem_blocks_indexOf {C : Classifier α T} (P : StatePartition C) (q : Fin C.size) :
    q ∈ P.blocks[(P.indexOf q).val] :=
  Classical.choose_spec (P.cover q)

/-- `P.indexOf q = i` iff `q ∈ P.blocks[i]`. -/
theorem indexOf_eq_iff {C : Classifier α T} (P : StatePartition C) (q : Fin C.size)
    (i : Fin P.blocks.length) : P.indexOf q = i ↔ q ∈ P.blocks[i.val] := by
  constructor
  · rintro rfl
    exact P.mem_blocks_indexOf q
  · intro hq
    exact P.eq_of_mem_blocks (P.mem_blocks_indexOf q) hq

/-- Two states belong to the same block of `P`. -/
def SameBlock {C : Classifier α T} (P : StatePartition C) (i j : Fin C.size) : Prop :=
  ∃ k : Fin P.blocks.length, i ∈ P.blocks[k.val] ∧ j ∈ P.blocks[k.val]

theorem sameBlock_iff_indexOf_eq {C : Classifier α T} (P : StatePartition C) (i j : Fin C.size) :
    P.SameBlock i j ↔ P.indexOf i = P.indexOf j := by
  constructor
  · rintro ⟨k, hi, hj⟩
    rw [(P.indexOf_eq_iff i k).2 hi, (P.indexOf_eq_iff j k).2 hj]
  · intro heq
    refine ⟨P.indexOf i, P.mem_blocks_indexOf i, ?_⟩
    rw [heq]
    exact P.mem_blocks_indexOf j

theorem SameBlock.refl {C : Classifier α T} (P : StatePartition C) (i : Fin C.size) :
    P.SameBlock i i :=
  (P.sameBlock_iff_indexOf_eq i i).2 rfl

theorem SameBlock.symm {C : Classifier α T} {P : StatePartition C} {i j : Fin C.size}
    (h : P.SameBlock i j) : P.SameBlock j i :=
  (P.sameBlock_iff_indexOf_eq j i).2 ((P.sameBlock_iff_indexOf_eq i j).1 h).symm

theorem SameBlock.trans {C : Classifier α T} {P : StatePartition C} {i j k : Fin C.size}
    (h₁ : P.SameBlock i j) (h₂ : P.SameBlock j k) : P.SameBlock i k :=
  (P.sameBlock_iff_indexOf_eq i k).2
    (((P.sameBlock_iff_indexOf_eq i j).1 h₁).trans ((P.sameBlock_iff_indexOf_eq j k).1 h₂))

/-- A partition is a congruence on `C` when equivalent states share tokens and have
block-equivalent transitions on every symbol (`Sect_minimization`). -/
def IsCongruence {C : Classifier α T} (P : StatePartition C) : Prop :=
  (∀ i j, P.SameBlock i j → C.token i = C.token j) ∧
  (∀ i j, P.SameBlock i j → ∀ σ, Option.Rel P.SameBlock (C.stepDet i σ) (C.stepDet j σ))

theorem isCongruence_iff {C : Classifier α T} {P : StatePartition C} :
    P.IsCongruence ↔
      (∀ i j, P.SameBlock i j → C.token i = C.token j) ∧
      (∀ i j, P.SameBlock i j → ∀ σ, Option.Rel P.SameBlock (C.stepDet i σ) (C.stepDet j σ)) :=
  Iff.rfl

/-- Every congruence partition refines `StateEquiv`. -/
theorem stateEquiv_of_isCongruence {C : Classifier α T} {P : StatePartition C}
    (hcong : P.IsCongruence) {i j : Fin C.size} (h : P.SameBlock i j) : C.StateEquiv i j :=
  stateEquiv_of_congruence P.SameBlock hcong.1 hcong.2 i j h

private noncomputable def fiberOf (C : Classifier α T) {β : Type*} (f : Fin C.size → β)
    (q : Fin C.size) : Finset (Fin C.size) :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun r ↦ f r = f q

private theorem mem_fiberOf_iff (C : Classifier α T) {β : Type*} (f : Fin C.size → β)
    (q r : Fin C.size) : r ∈ fiberOf C f q ↔ f r = f q := by
  classical
  simp [fiberOf]

/-- Initial partition induced by an arbitrary function `f : Fin C.size → β`: states `i` and `j`
lie in the same block iff `f i = f j` (`Def_min_data`). -/
noncomputable def ofFun (C : Classifier α T) {β : Type*} (f : Fin C.size → β) :
    StatePartition C where
  blocks := (Finset.univ.image (fiberOf C f)).toList
  nonempty_blocks B hB := by
    rw [Finset.mem_toList, Finset.mem_image] at hB
    obtain ⟨q, _, rfl⟩ := hB
    exact ⟨q, (mem_fiberOf_iff C f q q).2 rfl⟩
  pairwise_disjoint := by
    have hnodup : (Finset.univ.image (fiberOf C f)).toList.Nodup := Finset.nodup_toList _
    refine hnodup.imp_of_mem ?_
    intro A B hA hB hne
    rw [Finset.mem_toList, Finset.mem_image] at hA hB
    obtain ⟨q₁, _, rfl⟩ := hA
    obtain ⟨q₂, _, rfl⟩ := hB
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    apply hne
    ext s
    simp only [mem_fiberOf_iff] at hr₁ hr₂ ⊢
    rw [← hr₁, hr₂]
  cover q := by
    have hmem : fiberOf C f q ∈ (Finset.univ.image (fiberOf C f)).toList := by
      rw [Finset.mem_toList, Finset.mem_image]
      exact ⟨q, Finset.mem_univ q, rfl⟩
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨⟨i, hi⟩, heq.symm ▸ (mem_fiberOf_iff C f q q).2 rfl⟩

/-- Two states lie in the same block of `StatePartition.ofFun C f` iff `f i = f j`
(`Def_min_data`). -/
theorem sameBlock_ofFun_iff (C : Classifier α T) {β : Type*} (f : Fin C.size → β)
    (i j : Fin C.size) : (StatePartition.ofFun C f).SameBlock i j ↔ f i = f j := by
  constructor
  · rintro ⟨k, hi, hj⟩
    have hmem : (StatePartition.ofFun C f).blocks[k.val] ∈
        (Finset.univ.image (fiberOf C f)).toList := List.getElem_mem k.isLt
    rw [Finset.mem_toList, Finset.mem_image] at hmem
    obtain ⟨q, _, hq⟩ := hmem
    change i ∈ (StatePartition.ofFun C f).blocks[k.val] at hi
    change j ∈ (StatePartition.ofFun C f).blocks[k.val] at hj
    rw [← hq, mem_fiberOf_iff] at hi hj
    exact hi.trans hj.symm
  · intro heq
    have hmem : fiberOf C f i ∈ (StatePartition.ofFun C f).blocks := by
      change fiberOf C f i ∈ (Finset.univ.image (fiberOf C f)).toList
      rw [Finset.mem_toList, Finset.mem_image]
      exact ⟨i, Finset.mem_univ i, rfl⟩
    obtain ⟨k, hk, hblk⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨⟨k, hk⟩, ?_, ?_⟩
    · rw [hblk, mem_fiberOf_iff]
    · rw [hblk, mem_fiberOf_iff]
      exact heq.symm

end StatePartition

end Partitions

section HopcroftAlgorithm

/-- Predicate asserting that state `x` has a `σ`-transition landing inside `Y`. -/
private def transTo (C : Classifier α T) (x : Fin C.size) (σ : α)
    (Y : Finset (Fin C.size)) : Prop :=
  ∃ q ∈ Y, C.stepDet x σ = some q

private theorem transTo_union (C : Classifier α T) (x : Fin C.size) (σ : α)
    (A B : Finset (Fin C.size)) :
    transTo C x σ (A ∪ B) ↔ transTo C x σ A ∨ transTo C x σ B := by
  constructor
  · rintro ⟨q, hq, hstep⟩
    rcases Finset.mem_union.1 hq with hA | hB
    · exact Or.inl ⟨q, hA, hstep⟩
    · exact Or.inr ⟨q, hB, hstep⟩
  · rintro (⟨q, hA, hstep⟩ | ⟨q, hB, hstep⟩)
    · exact ⟨q, Finset.mem_union_left B hA, hstep⟩
    · exact ⟨q, Finset.mem_union_right A hB, hstep⟩

private theorem not_transTo_of_disjoint (C : Classifier α T) (x : Fin C.size) (σ : α)
    {A B : Finset (Fin C.size)} (hdisj : Disjoint A B) (hA : transTo C x σ A) :
    ¬ transTo C x σ B := by
  rintro ⟨q₂, hq₂, hstep₂⟩
  obtain ⟨q₁, hq₁, hstep₁⟩ := hA
  have heq : q₁ = q₂ := Option.some_injective _ (hstep₁.symm.trans hstep₂)
  subst heq
  exact Finset.disjoint_left.1 hdisj hq₁ hq₂

/-- Determinism subtraction: if `A` and `B` are disjoint, transitioning into `A` is equivalent to
transitioning into `A ∪ B` and not into `B`. -/
private theorem transTo_left_iff_of_disjoint (C : Classifier α T) (x : Fin C.size) (σ : α)
    {A B : Finset (Fin C.size)} (hdisj : Disjoint A B) :
    transTo C x σ A ↔ transTo C x σ (A ∪ B) ∧ ¬ transTo C x σ B := by
  constructor
  · intro hA
    exact ⟨(transTo_union C x σ A B).2 (Or.inl hA), not_transTo_of_disjoint C x σ hdisj hA⟩
  · rintro ⟨hAB, hnotB⟩
    rcases (transTo_union C x σ A B).1 hAB with hA | hB
    · exact hA
    · exact absurd hB hnotB

/-- Core Hopcroft loop invariant: two states in the same block agree on transitions into all blocks
as soon as they agree on transitions into all unchecked blocks `U`. -/
private def HopcroftInv (C : Classifier α T) (P : StatePartition C) (U : List ℕ) : Prop :=
  ∀ (b : Fin P.blocks.length) (x : Fin C.size), x ∈ P.blocks[b.val] →
    ∀ (y : Fin C.size), y ∈ P.blocks[b.val] → ∀ σ : α,
      (∀ u ∈ U, ∀ hu : u < P.blocks.length,
        transTo C x σ P.blocks[u] ↔ transTo C y σ P.blocks[u]) →
      ∀ (k : Fin P.blocks.length),
        transTo C x σ P.blocks[k.val] ↔ transTo C y σ P.blocks[k.val]

/-- Every `StateEquiv`-pair stays in the same block of `P`. -/
private def RefinesStateEquiv (C : Classifier α T) (P : StatePartition C) : Prop :=
  ∀ i j : Fin C.size, C.StateEquiv i j → P.SameBlock i j

/-- States in the same block of `P` share the same token. -/
private def RespectsToken (C : Classifier α T) (P : StatePartition C) : Prop :=
  ∀ i j : Fin C.size, P.SameBlock i j → C.token i = C.token j

/-- Internal worklist state `(P, U)` of Hopcroft's algorithm (`Def_hopcroft_algorithm`). -/
private structure HopcroftState (C : Classifier α T) where
  part : StatePartition C
  unchecked : List ℕ
  unchecked_nodup : unchecked.Nodup
  unchecked_lt : ∀ u ∈ unchecked, u < part.blocks.length

private theorem inter_union_sdiff_eq {β : Type*} [DecidableEq β] (A B : Finset β) :
    (A ∩ B) ∪ (A \ B) = A := by
  ext x
  simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
  tauto

/-- Single block split (`Def_refine_sim`): replace `P_i` with the larger of `P_i ∩ F` and
`P_i \ F`, and append the smaller half at index `p`. -/
private def splitBlock {C : Classifier α T} (P : StatePartition C) (i : Fin P.blocks.length)
    (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty) :
    StatePartition C :=
  let inter := P.blocks[i.val] ∩ F
  let diff := P.blocks[i.val] \ F
  let kept := if inter.card < diff.card then diff else inter
  let pushed := if inter.card < diff.card then inter else diff
  have hkept_ne : kept.Nonempty := by dsimp only [kept]; split_ifs <;> assumption
  have hpushed_ne : pushed.Nonempty := by dsimp only [pushed]; split_ifs <;> assumption
  have hkept_sub : kept ⊆ P.blocks[i.val] := by
    dsimp only [kept]
    split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.inter_subset_left
  have hpushed_sub : pushed ⊆ P.blocks[i.val] := by
    dsimp only [pushed]
    split_ifs
    · exact Finset.inter_subset_left
    · exact Finset.sdiff_subset
  have hdisj_kp : Disjoint kept pushed := by
    dsimp only [kept, pushed]
    split_ifs
    · exact Finset.disjoint_sdiff_inter _ _
    · exact (Finset.disjoint_sdiff_inter _ _).symm
  have hunion : kept ∪ pushed = P.blocks[i.val] := by
    dsimp only [kept, pushed]
    split_ifs
    · rw [Finset.union_comm]; exact inter_union_sdiff_eq _ _
    · exact inter_union_sdiff_eq _ _
  { blocks := P.blocks.set i.val kept ++ [pushed]
    nonempty_blocks := fun B hB ↦ by
      simp only [List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hB
        simp only [List.length_set] at hk
        by_cases hki : k = i.val
        · subst hki
          rw [List.getElem_set_self]
          exact hkept_ne
        · rw [List.getElem_set_ne (Ne.symm hki)]
          exact P.nonempty_blocks _ (List.getElem_mem hk)
      · exact hpushed_ne
    pairwise_disjoint := by
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simp only [List.length_append, List.length_set, List.length_singleton] at ha hb
      by_cases hb_last : b = P.blocks.length
      · subst hb_last
        have ha_lt : a < P.blocks.length := by omega
        rw [List.getElem_append_left (by simp [ha_lt]),
          List.getElem_append_right (by simp)]
        simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero]
        by_cases hai : a = i.val
        · subst hai
          rw [List.getElem_set_self]
          exact hdisj_kp
        · rw [List.getElem_set_ne (Ne.symm hai)]
          exact (P.disjoint_blocks ha_lt i.isLt hai).mono_right hpushed_sub
      · have hb_lt : b < P.blocks.length := by omega
        have ha_lt : a < P.blocks.length := by omega
        rw [List.getElem_append_left (by simp [ha_lt]),
          List.getElem_append_left (by simp [hb_lt])]
        have hdisj_orig := P.disjoint_blocks ha_lt hb_lt (Nat.ne_of_lt hab)
        by_cases hai : a = i.val
        · subst hai
          rw [List.getElem_set_self, List.getElem_set_ne (Nat.ne_of_lt hab)]
          exact hdisj_orig.mono_left hkept_sub
        · by_cases hbi : b = i.val
          · subst hbi
            rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_self]
            exact hdisj_orig.mono_right hkept_sub
          · rw [List.getElem_set_ne (Ne.symm hai), List.getElem_set_ne (Ne.symm hbi)]
            exact hdisj_orig
    cover := fun q ↦ by
      obtain ⟨k, hk⟩ := P.cover q
      by_cases hki : k = i
      · subst hki
        rw [← hunion, Finset.mem_union] at hk
        rcases hk with hq | hq
        · refine ⟨⟨k.val, by simp; omega⟩, ?_⟩
          rw [List.getElem_append_left (by simp [k.isLt]), List.getElem_set_self]
          exact hq
        · refine ⟨⟨P.blocks.length, by simp⟩, ?_⟩
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero]
          exact hq
      · refine ⟨⟨k.val, by simp; omega⟩, ?_⟩
        rw [List.getElem_append_left (by simp [k.isLt]),
          List.getElem_set_ne (fun h ↦ hki (Fin.ext h.symm))]
        exact hk }

private theorem splitBlock_length {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty) :
    (splitBlock P i F hinter hdiff).blocks.length = P.blocks.length + 1 := by
  simp [splitBlock]

private theorem splitBlock_getElem_ne {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty)
    {k : ℕ} (hk : k < P.blocks.length) (hne : k ≠ i.val) :
    (splitBlock P i F hinter hdiff).blocks[k]'(by rw [splitBlock_length]; omega) = P.blocks[k] := by
  simp only [splitBlock]
  rw [List.getElem_append_left (by simp [hk]), List.getElem_set_ne (Ne.symm hne)]

private theorem splitBlock_union_self {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty) :
    (splitBlock P i F hinter hdiff).blocks[i.val]'(by rw [splitBlock_length]; omega) ∪
      (splitBlock P i F hinter hdiff).blocks[P.blocks.length]'(by rw [splitBlock_length]; omega) =
      P.blocks[i.val] := by
  simp only [splitBlock]
  rw [List.getElem_append_left (by simp [i.isLt]), List.getElem_set_self,
    List.getElem_append_right (by simp)]
  simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero]
  split_ifs
  · rw [Finset.union_comm]; exact inter_union_sdiff_eq _ _
  · exact inter_union_sdiff_eq _ _

private theorem splitBlock_disjoint_self {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty) :
    Disjoint
      ((splitBlock P i F hinter hdiff).blocks[i.val]'(by rw [splitBlock_length]; omega))
      ((splitBlock P i F hinter hdiff).blocks[P.blocks.length]'(by
        rw [splitBlock_length]; omega)) :=
  (splitBlock P i F hinter hdiff).disjoint_blocks
    (by rw [splitBlock_length]; omega) (by rw [splitBlock_length]; omega) (Nat.ne_of_lt i.isLt)

private theorem splitBlock_pure_i {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty)
    {x y : Fin C.size}
    (hx : x ∈ (splitBlock P i F hinter hdiff).blocks[i.val]'(by rw [splitBlock_length]; omega))
    (hy : y ∈ (splitBlock P i F hinter hdiff).blocks[i.val]'(by rw [splitBlock_length]; omega)) :
    x ∈ F ↔ y ∈ F := by
  simp only [splitBlock, List.getElem_append_left (show i.val < (P.blocks.set i.val _).length by
    simp [i.isLt]), List.getElem_set_self] at hx hy
  split_ifs at hx hy
  · simp only [Finset.mem_sdiff] at hx hy
    exact iff_of_false hx.2 hy.2
  · simp only [Finset.mem_inter] at hx hy
    exact iff_of_true hx.2 hy.2

private theorem splitBlock_pure_last {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty)
    {x y : Fin C.size}
    (hx : x ∈ (splitBlock P i F hinter hdiff).blocks[P.blocks.length]'(by
      rw [splitBlock_length]; omega))
    (hy : y ∈ (splitBlock P i F hinter hdiff).blocks[P.blocks.length]'(by
      rw [splitBlock_length]; omega)) :
    x ∈ F ↔ y ∈ F := by
  simp only [splitBlock] at hx hy
  rw [List.getElem_append_right (by simp)] at hx hy
  simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero] at hx hy
  split_ifs at hx hy
  · simp only [Finset.mem_inter] at hx hy
    exact iff_of_true hx.2 hy.2
  · simp only [Finset.mem_sdiff] at hx hy
    exact iff_of_false hx.2 hy.2

private theorem splitBlock_refines {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty)
    {x y : Fin C.size} (h : (splitBlock P i F hinter hdiff).SameBlock x y) :
    P.SameBlock x y := by
  obtain ⟨k, hx, hy⟩ := h
  have hlen := splitBlock_length P i F hinter hdiff
  by_cases hklast : k.val = P.blocks.length
  · have hunion := splitBlock_union_self P i F hinter hdiff
    refine ⟨i, ?_, ?_⟩
    · rw [← hunion]
      exact Finset.mem_union_right _ (by simpa [hklast] using hx)
    · rw [← hunion]
      exact Finset.mem_union_right _ (by simpa [hklast] using hy)
  · have hklt : k.val < P.blocks.length := by omega
    by_cases hki : k.val = i.val
    · have hunion := splitBlock_union_self P i F hinter hdiff
      refine ⟨i, ?_, ?_⟩
      · rw [← hunion]
        exact Finset.mem_union_left _ (by simpa [hki] using hx)
      · rw [← hunion]
        exact Finset.mem_union_left _ (by simpa [hki] using hy)
    · refine ⟨⟨k.val, hklt⟩, ?_, ?_⟩
      · rwa [splitBlock_getElem_ne P i F hinter hdiff hklt hki] at hx
      · rwa [splitBlock_getElem_ne P i F hinter hdiff hklt hki] at hy

private theorem splitBlock_preserves_hopcroftInv {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty)
    {U : List ℕ} (hinv : HopcroftInv C P U) :
    HopcroftInv C (splitBlock P i F hinter hdiff) (P.blocks.length :: U) := by
  set P' := splitBlock P i F hinter hdiff
  have hlen : P'.blocks.length = P.blocks.length + 1 := splitBlock_length P i F hinter hdiff
  have hunion : P'.blocks[i.val]'(by omega) ∪ P'.blocks[P.blocks.length]'(by omega) =
      P.blocks[i.val] := splitBlock_union_self P i F hinter hdiff
  have hdisj : Disjoint (P'.blocks[i.val]'(by omega)) (P'.blocks[P.blocks.length]'(by omega)) :=
    splitBlock_disjoint_self P i F hinter hdiff
  intro b x hx y hy σ hU'
  have hsame : P.SameBlock x y := splitBlock_refines P i F hinter hdiff ⟨b, hx, hy⟩
  obtain ⟨b₀, hx₀, hy₀⟩ := hsame
  have hp_iff : transTo C x σ (P'.blocks[P.blocks.length]'(by omega)) ↔
      transTo C y σ (P'.blocks[P.blocks.length]'(by omega)) :=
    hU' P.blocks.length (List.mem_cons_self ..) (by omega)
  have hU_orig : ∀ u ∈ U, ∀ hu : u < P.blocks.length,
      transTo C x σ P.blocks[u] ↔ transTo C y σ P.blocks[u] := by
    intro u hu hult
    by_cases hui : u = i.val
    · subst hui
      rw [← hunion, transTo_union, transTo_union]
      have hi_iff := hU' i.val (List.mem_cons_of_mem _ hu) (by omega)
      exact or_congr hi_iff hp_iff
    · have hget := splitBlock_getElem_ne P i F hinter hdiff hult hui
      have h' := hU' u (List.mem_cons_of_mem _ hu) (by omega)
      simpa [P', hget] using h'
  have hall_orig := hinv b₀ x hx₀ y hy₀ σ hU_orig
  intro k
  by_cases hklast : k.val = P.blocks.length
  · simpa [hklast] using hp_iff
  · have hklt : k.val < P.blocks.length := by omega
    by_cases hki : k.val = i.val
    · have horig_i := hall_orig i
      have hleft_x := transTo_left_iff_of_disjoint C x σ hdisj
      have hleft_y := transTo_left_iff_of_disjoint C y σ hdisj
      rw [hunion] at hleft_x hleft_y
      have hiff : transTo C x σ (P'.blocks[i.val]'(by omega)) ↔
          transTo C y σ (P'.blocks[i.val]'(by omega)) := by
        rw [hleft_x, hleft_y]
        exact and_congr horig_i (not_congr hp_iff)
      simpa [hki] using hiff
    · have hget := splitBlock_getElem_ne P i F hinter hdiff hklt hki
      have horig := hall_orig ⟨k.val, hklt⟩
      simpa [P', hget] using horig

private theorem splitBlock_preserves_refinesStateEquiv {C : Classifier α T} (P : StatePartition C)
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty)
    (hF : ∀ x y, C.StateEquiv x y → (x ∈ F ↔ y ∈ F))
    (href : RefinesStateEquiv C P) :
    RefinesStateEquiv C (splitBlock P i F hinter hdiff) := by
  set P' := splitBlock P i F hinter hdiff
  have hlen : P'.blocks.length = P.blocks.length + 1 := splitBlock_length P i F hinter hdiff
  intro x y hxy
  obtain ⟨k, hx, hy⟩ := href x y hxy
  by_cases hki : k = i
  · subst hki
    have hFxy : x ∈ F ↔ y ∈ F := hF x y hxy
    have hunion := splitBlock_union_self P k F hinter hdiff
    have hx' : x ∈ P'.blocks[k.val]'(by omega) ∪ P'.blocks[P.blocks.length]'(by omega) := by
      rwa [hunion]
    have hy' : y ∈ P'.blocks[k.val]'(by omega) ∪ P'.blocks[P.blocks.length]'(by omega) := by
      rwa [hunion]
    simp only [Finset.mem_union] at hx' hy'
    rcases hx' with hx1 | hx2 <;> rcases hy' with hy1 | hy2
    · exact ⟨⟨k.val, by omega⟩, hx1, hy1⟩
    · exfalso
      simp only [P', splitBlock] at hx1 hy2
      rw [List.getElem_append_left (by simp [k.isLt]), List.getElem_set_self] at hx1
      rw [List.getElem_append_right (by simp)] at hy2
      simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero] at hy2
      split_ifs at hx1 hy2
      · simp only [Finset.mem_sdiff, Finset.mem_inter] at hx1 hy2
        exact hx1.2 (hFxy.2 hy2.2)
      · simp only [Finset.mem_sdiff, Finset.mem_inter] at hx1 hy2
        exact hy2.2 (hFxy.1 hx1.2)
    · exfalso
      simp only [P', splitBlock] at hx2 hy1
      rw [List.getElem_append_right (by simp)] at hx2
      simp only [List.length_set, Nat.sub_self, List.getElem_cons_zero] at hx2
      rw [List.getElem_append_left (by simp [k.isLt]), List.getElem_set_self] at hy1
      split_ifs at hx2 hy1
      · simp only [Finset.mem_sdiff, Finset.mem_inter] at hx2 hy1
        exact hy1.2 (hFxy.1 hx2.2)
      · simp only [Finset.mem_sdiff, Finset.mem_inter] at hx2 hy1
        exact hx2.2 (hFxy.2 hy1.2)
    · exact ⟨⟨P.blocks.length, by omega⟩, hx2, hy2⟩
  · have hne : k.val ≠ i.val := fun h ↦ hki (Fin.ext h)
    refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
    · rwa [show P'.blocks[k.val]'(by omega) = P.blocks[k.val] from
        splitBlock_getElem_ne P i F hinter hdiff k.isLt hne]
    · rwa [show P'.blocks[k.val]'(by omega) = P.blocks[k.val] from
        splitBlock_getElem_ne P i F hinter hdiff k.isLt hne]

/-- Split block `k` of `st` against `F` if it straddles `F` (`Def_refine_sim`). -/
private def splitAt (C : Classifier α T) (F : Finset (Fin C.size))
    (st : HopcroftState C) (k : ℕ) (hlt : k < st.part.blocks.length) : HopcroftState C :=
  if hsplit : (st.part.blocks[k] ∩ F).Nonempty ∧ (st.part.blocks[k] \ F).Nonempty then
    let P' := splitBlock st.part ⟨k, hlt⟩ F hsplit.1 hsplit.2
    { part := P'
      unchecked := st.part.blocks.length :: st.unchecked
      unchecked_nodup := List.nodup_cons.2
        ⟨fun hmem ↦ Nat.lt_irrefl _ (st.unchecked_lt _ hmem), st.unchecked_nodup⟩
      unchecked_lt := fun v hv ↦ by
        have hlen : P'.blocks.length = st.part.blocks.length + 1 :=
          splitBlock_length st.part ⟨k, hlt⟩ F hsplit.1 hsplit.2
        rcases List.mem_cons.1 hv with rfl | hv'
        · omega
        · have := st.unchecked_lt v hv'; omega }
  else
    st

/-- Scan blocks `0, …, k - 1` of `st.part`, splitting each block that straddles `F` and pushing
the smaller half's fresh index onto `st.unchecked` (`Def_hopcroft_algorithm` refinement). -/
private def refineBySetAux (C : Classifier α T) (F : Finset (Fin C.size))
    (st : HopcroftState C) : (k : ℕ) → k ≤ st.part.blocks.length → HopcroftState C
  | 0, _ => st
  | k + 1, hk =>
    let st₁ := refineBySetAux C F st k (Nat.le_of_succ_le hk)
    if hlt : k < st₁.part.blocks.length then
      splitAt C F st₁ k hlt
    else
      st₁

private theorem refineBySetAux_succ_of_lt (C : Classifier α T) (F : Finset (Fin C.size))
    (st : HopcroftState C) (k : ℕ) (hk : k + 1 ≤ st.part.blocks.length)
    (hlt : k < (refineBySetAux C F st k (Nat.le_of_succ_le hk)).part.blocks.length) :
    refineBySetAux C F st (k + 1) hk =
      splitAt C F (refineBySetAux C F st k (Nat.le_of_succ_le hk)) k hlt := by
  simp only [refineBySetAux, hlt, ↓reduceDIte]

/-- Refine `(P, U)` with a set `F` (`Def_hopcroft_algorithm` / `Def_refine_sim`). -/
private def refineBySet (C : Classifier α T) (F : Finset (Fin C.size))
    (st : HopcroftState C) : HopcroftState C :=
  refineBySetAux C F st st.part.blocks.length le_rfl

/-- Bundle of preservation properties for `refineBySetAux`. -/
private theorem refineBySetAux_props (C : Classifier α T) (F : Finset (Fin C.size))
    (st : HopcroftState C) (k : ℕ) (hk : k ≤ st.part.blocks.length) :
    let st' := refineBySetAux C F st k hk
    st.part.blocks.length ≤ st'.part.blocks.length ∧
    2 * (C.size - st'.part.blocks.length) + st'.unchecked.length ≤
      2 * (C.size - st.part.blocks.length) + st.unchecked.length ∧
    (∀ x y, st'.part.SameBlock x y → st.part.SameBlock x y) ∧
    (∀ u ∈ st.unchecked, u ∈ st'.unchecked) ∧
    (∀ u ∈ st'.unchecked, u ∈ st.unchecked ∨ st.part.blocks.length ≤ u) ∧
    (∀ (b : ℕ) (hb_lt : b < st'.part.blocks.length), b < k ∨ st.part.blocks.length ≤ b →
      ∀ x ∈ st'.part.blocks[b]'hb_lt, ∀ y ∈ st'.part.blocks[b]'hb_lt, x ∈ F ↔ y ∈ F) := by
  induction k with
  | zero =>
    dsimp only [refineBySetAux]
    refine ⟨le_rfl, le_rfl, fun _ _ h ↦ h, fun _ h ↦ h, fun _ h ↦ Or.inl h, ?_⟩
    intro b hb_lt hb
    omega
  | succ k ih =>
    obtain ⟨hlen1, hmeas1, href1, hsub1, hnew1, hpure1⟩ := ih (Nat.le_of_succ_le hk)
    set st₁ := refineBySetAux C F st k (Nat.le_of_succ_le hk)
    have hlt : k < st₁.part.blocks.length := by omega
    dsimp only
    rw [refineBySetAux_succ_of_lt C F st k hk hlt]
    unfold splitAt
    split_ifs with hsplit
    · dsimp only
      have hlenP' : (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).blocks.length =
          st₁.part.blocks.length + 1 :=
        splitBlock_length st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2
      have hle_size : (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).blocks.length ≤ C.size :=
        (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).blocks_length_le
      change st.part.blocks.length ≤
          (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).blocks.length ∧
        2 * (C.size - (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).blocks.length) +
          (st₁.part.blocks.length :: st₁.unchecked).length ≤
            2 * (C.size - st.part.blocks.length) + st.unchecked.length ∧
        (∀ x y, (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).SameBlock x y →
          st.part.SameBlock x y) ∧
        (∀ u ∈ st.unchecked, u ∈ st₁.part.blocks.length :: st₁.unchecked) ∧
        (∀ u ∈ st₁.part.blocks.length :: st₁.unchecked,
          u ∈ st.unchecked ∨ st.part.blocks.length ≤ u) ∧
        (∀ (b : ℕ) (hb_lt : b < (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).blocks.length),
          b < k + 1 ∨ st.part.blocks.length ≤ b →
          ∀ x ∈ (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).blocks[b]'hb_lt,
          ∀ y ∈ (splitBlock st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2).blocks[b]'hb_lt,
            x ∈ F ↔ y ∈ F)
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro x y hxy
        exact href1 x y (splitBlock_refines st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2 hxy)
      · intro u hu
        exact List.mem_cons_of_mem _ (hsub1 u hu)
      · intro u hu
        rcases List.mem_cons.1 hu with rfl | hu'
        · exact Or.inr hlen1
        · exact hnew1 u hu'
      · intro b hb_lt hb x hx y hy
        by_cases hblast : b = st₁.part.blocks.length
        · exact splitBlock_pure_last st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2
            (by simpa [hblast] using hx) (by simpa [hblast] using hy)
        · have hblt : b < st₁.part.blocks.length := by omega
          by_cases hbk : b = k
          · exact splitBlock_pure_i st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2
              (by simpa [hbk] using hx) (by simpa [hbk] using hy)
          · have hget := splitBlock_getElem_ne st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2 hblt hbk
            have hx' : x ∈ st₁.part.blocks[b] := by simpa [hget] using hx
            have hy' : y ∈ st₁.part.blocks[b] := by simpa [hget] using hy
            exact hpure1 b hblt (by omega) x hx' y hy'
    · refine ⟨hlen1, hmeas1, href1, hsub1, hnew1, ?_⟩
      intro b hb_lt hb x hx y hy
      by_cases hbk : b = k
      · have hnot : ¬ ((st₁.part.blocks[k] ∩ F).Nonempty ∧ (st₁.part.blocks[k] \ F).Nonempty) :=
          hsplit
        have hx' : x ∈ st₁.part.blocks[k] := by simpa [hbk] using hx
        have hy' : y ∈ st₁.part.blocks[k] := by simpa [hbk] using hy
        constructor
        · intro hxF
          by_contra hyF
          exact hnot ⟨⟨x, Finset.mem_inter.2 ⟨hx', hxF⟩⟩, ⟨y, Finset.mem_sdiff.2 ⟨hy', hyF⟩⟩⟩
        · intro hyF
          by_contra hxF
          exact hnot ⟨⟨y, Finset.mem_inter.2 ⟨hy', hyF⟩⟩, ⟨x, Finset.mem_sdiff.2 ⟨hx', hxF⟩⟩⟩
      · exact hpure1 b hb_lt (by omega) x hx y hy

/-- Track how the popped block `target` decomposes as a union of current blocks indexed by
`{u} ∪ U`. -/
private def TargetCovered (C : Classifier α T) (target : Finset (Fin C.size)) (u : ℕ)
    (P : StatePartition C) (U : List ℕ) : Prop :=
  ∃ Tidx : Finset ℕ, u ∈ Tidx ∧
    (∀ j ∈ Tidx, j < P.blocks.length) ∧
    (∀ j ∈ Tidx, j = u ∨ j ∈ U) ∧
    (∀ q : Fin C.size, q ∈ target ↔ ∃ j ∈ Tidx, ∃ hj : j < P.blocks.length, q ∈ P.blocks[j])

private theorem splitBlock_preserves_targetCovered {C : Classifier α T}
    {target : Finset (Fin C.size)} {u : ℕ} {P : StatePartition C} {U : List ℕ}
    (i : Fin P.blocks.length) (F : Finset (Fin C.size))
    (hinter : (P.blocks[i.val] ∩ F).Nonempty) (hdiff : (P.blocks[i.val] \ F).Nonempty)
    (hcov : TargetCovered C target u P U) :
    TargetCovered C target u (splitBlock P i F hinter hdiff) (P.blocks.length :: U) := by
  set P' := splitBlock P i F hinter hdiff
  have hlen : P'.blocks.length = P.blocks.length + 1 := splitBlock_length P i F hinter hdiff
  have hunion := splitBlock_union_self P i F hinter hdiff
  obtain ⟨Tidx, hu, hlt, hinU, hiff⟩ := hcov
  by_cases hiT : i.val ∈ Tidx
  · refine ⟨insert P.blocks.length Tidx, Finset.mem_insert_of_mem hu, ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · omega
      · have := hlt j hj'; omega
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj'
      · exact Or.inr (List.mem_cons_self ..)
      · rcases hinU j hj' with rfl | hjU
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hjU)
    · intro q
      rw [hiff q]
      constructor
      · rintro ⟨j, hjT, hjlt, hq⟩
        by_cases hji : j = i.val
        · subst hji
          rw [← hunion, Finset.mem_union] at hq
          rcases hq with h1 | h2
          · exact ⟨i.val, Finset.mem_insert_of_mem hjT, by omega, h1⟩
          · exact ⟨P.blocks.length, Finset.mem_insert_self _ _, by omega, h2⟩
        · refine ⟨j, Finset.mem_insert_of_mem hjT, by omega, ?_⟩
          rwa [show P'.blocks[j]'(by omega) = P.blocks[j] from
            splitBlock_getElem_ne P i F hinter hdiff hjlt hji]
      · rintro ⟨j, hjT, hjlt, hq⟩
        rcases Finset.mem_insert.1 hjT with rfl | hj'
        · refine ⟨i.val, hiT, i.isLt, ?_⟩
          rw [← hunion]
          exact Finset.mem_union_right _ hq
        · have hjorig := hlt j hj'
          by_cases hji : j = i.val
          · subst hji
            refine ⟨i.val, hiT, i.isLt, ?_⟩
            rw [← hunion]
            exact Finset.mem_union_left _ hq
          · refine ⟨j, hj', hjorig, ?_⟩
            rwa [show P'.blocks[j]'(by omega) = P.blocks[j] from
              splitBlock_getElem_ne P i F hinter hdiff hjorig hji] at hq
  · refine ⟨Tidx, hu, fun j hj ↦ by have := hlt j hj; omega, ?_, ?_⟩
    · intro j hj
      rcases hinU j hj with rfl | hjU
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hjU)
    · intro q
      rw [hiff q]
      constructor
      · rintro ⟨j, hjT, hjlt, hq⟩
        have hji : j ≠ i.val := fun h ↦ hiT (h ▸ hjT)
        refine ⟨j, hjT, by omega, ?_⟩
        rwa [show P'.blocks[j]'(by omega) = P.blocks[j] from
          splitBlock_getElem_ne P i F hinter hdiff hjlt hji]
      · rintro ⟨j, hjT, hjlt, hq⟩
        have hjorig := hlt j hjT
        have hji : j ≠ i.val := fun h ↦ hiT (h ▸ hjT)
        refine ⟨j, hjT, hjorig, ?_⟩
        rwa [show P'.blocks[j]'(by omega) = P.blocks[j] from
          splitBlock_getElem_ne P i F hinter hdiff hjorig hji] at hq

private theorem refineBySetAux_invs (C : Classifier α T) (F : Finset (Fin C.size))
    (st : HopcroftState C) (k : ℕ) (hk : k ≤ st.part.blocks.length)
    (u : ℕ) (target : Finset (Fin C.size))
    (hinv : HopcroftInv C st.part (u :: st.unchecked))
    (hcov : TargetCovered C target u st.part st.unchecked)
    (hF : ∀ x y, C.StateEquiv x y → (x ∈ F ↔ y ∈ F))
    (href : RefinesStateEquiv C st.part) :
    let st' := refineBySetAux C F st k hk
    HopcroftInv C st'.part (u :: st'.unchecked) ∧
    TargetCovered C target u st'.part st'.unchecked ∧
    RefinesStateEquiv C st'.part := by
  induction k with
  | zero =>
    dsimp only [refineBySetAux]
    exact ⟨hinv, hcov, href⟩
  | succ k ih =>
    obtain ⟨hinv1, hcov1, href1⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hlen1, _, _, _, _, _⟩ := refineBySetAux_props C F st k (Nat.le_of_succ_le hk)
    set st₁ := refineBySetAux C F st k (Nat.le_of_succ_le hk)
    have hlt : k < st₁.part.blocks.length := by omega
    dsimp only
    rw [refineBySetAux_succ_of_lt C F st k hk hlt]
    unfold splitAt
    split_ifs with hsplit
    · refine ⟨?_, ?_, splitBlock_preserves_refinesStateEquiv st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2
        hF href1⟩
      · have hinv' := splitBlock_preserves_hopcroftInv st₁.part ⟨k, hlt⟩ F hsplit.1 hsplit.2 hinv1
        intro b x hx y hy σ hU
        refine hinv' b x hx y hy σ fun v hv hvlt ↦ ?_
        have hv' : v ∈ u :: st₁.part.blocks.length :: st₁.unchecked := by
          simp only [List.mem_cons] at hv ⊢
          tauto
        exact hU v hv' hvlt
      · exact splitBlock_preserves_targetCovered ⟨k, hlt⟩ F hsplit.1 hsplit.2 hcov1
    · exact ⟨hinv1, hcov1, href1⟩

/-- The preimage `F_σ = { i ∈ S | ∃ q ∈ target, C.stepDet i σ = some q }`
(`Def_hopcroft_algorithm`, step 3). -/
private noncomputable def preimageSet (C : Classifier α T) (S target : Finset (Fin C.size))
    (σ : α) : Finset (Fin C.size) :=
  let _ := Classical.propDecidable
  S.filter fun i ↦ ∃ q ∈ target, C.stepDet i σ = some q

private theorem mem_preimageSet_iff (C : Classifier α T) (S target : Finset (Fin C.size))
    (σ : α) (i : Fin C.size) :
    i ∈ preimageSet C S target σ ↔ i ∈ S ∧ transTo C i σ target := by
  classical
  simp [preimageSet, transTo]

/-- Refine `(P, U)` sequentially by `F_σ` for every `σ` in a list `bs` of border symbols. -/
private noncomputable def refineByBorders (C : Classifier α T) (S target : Finset (Fin C.size)) :
    List α → HopcroftState C → HopcroftState C
  | [], st => st
  | σ :: bs, st => refineByBorders C S target bs (refineBySet C (preimageSet C S target σ) st)

private theorem refineByBorders_props (C : Classifier α T) (S target : Finset (Fin C.size))
    (bs : List α) (st : HopcroftState C) :
    let st' := refineByBorders C S target bs st
    st.part.blocks.length ≤ st'.part.blocks.length ∧
    2 * (C.size - st'.part.blocks.length) + st'.unchecked.length ≤
      2 * (C.size - st.part.blocks.length) + st.unchecked.length ∧
    (∀ x y, st'.part.SameBlock x y → st.part.SameBlock x y) ∧
    (∀ u ∈ st'.unchecked, u ∈ st.unchecked ∨ st.part.blocks.length ≤ u) ∧
    (∀ σ ∈ bs, ∀ x y, st'.part.SameBlock x y →
      (x ∈ preimageSet C S target σ ↔ y ∈ preimageSet C S target σ)) := by
  induction bs generalizing st with
  | nil =>
    exact ⟨le_rfl, le_rfl, fun _ _ h ↦ h, fun _ h ↦ Or.inl h, fun _ h ↦ nomatch h⟩
  | cons σ bs ih =>
    dsimp only [refineByBorders]
    set F := preimageSet C S target σ
    set st₁ := refineBySet C F st
    obtain ⟨hlen1, hmeas1, href1, _, hnew1, hpure1⟩ :=
      refineBySetAux_props C F st st.part.blocks.length le_rfl
    obtain ⟨hlen2, hmeas2, href2, hnew2, hpure2⟩ := ih st₁
    refine ⟨le_trans hlen1 hlen2, le_trans hmeas2 hmeas1, fun x y h ↦ href1 x y (href2 x y h),
      ?_, ?_⟩
    · intro v hv
      rcases hnew2 v hv with hv1 | hvge
      · exact hnew1 v hv1
      · exact Or.inr (le_trans hlen1 hvge)
    · intro τ hτ x y hxy
      rcases List.mem_cons.1 hτ with rfl | hτ'
      · obtain ⟨b, hx, hy⟩ := href2 x y hxy
        exact hpure1 b.val b.isLt (Nat.lt_or_ge b.val st.part.blocks.length) x hx y hy
      · exact hpure2 τ hτ' x y hxy

private theorem refineByBorders_invs (C : Classifier α T) (S target : Finset (Fin C.size))
    (bs : List α) (st : HopcroftState C) (u : ℕ)
    (hS : ∀ q ∈ target, ∀ j, j ∈ C.backTrans q → j ∈ S)
    (htarget_sat : ∀ x y, C.StateEquiv x y → (x ∈ target ↔ y ∈ target))
    (hinv : HopcroftInv C st.part (u :: st.unchecked))
    (hcov : TargetCovered C target u st.part st.unchecked)
    (href : RefinesStateEquiv C st.part) :
    let st' := refineByBorders C S target bs st
    HopcroftInv C st'.part (u :: st'.unchecked) ∧
    TargetCovered C target u st'.part st'.unchecked ∧
    RefinesStateEquiv C st'.part := by
  induction bs generalizing st with
  | nil => exact ⟨hinv, hcov, href⟩
  | cons σ bs ih =>
    dsimp only [refineByBorders]
    have hF_sat : ∀ x y, C.StateEquiv x y →
        (x ∈ preimageSet C S target σ ↔ y ∈ preimageSet C S target σ) := by
      intro x y hxy
      rw [mem_preimageSet_iff, mem_preimageSet_iff]
      constructor
      · rintro ⟨_, q, hq, hstep⟩
        have hrel := hxy.stepDet_rel σ
        rw [hstep] at hrel
        cases hy_step : C.stepDet y σ with
        | none => rw [hy_step] at hrel; exact nomatch hrel
        | some q' =>
          rw [hy_step] at hrel
          cases hrel with
          | some hqq' =>
            have hq' : q' ∈ target := (htarget_sat q q' hqq').1 hq
            have hyS : y ∈ S := hS q' hq' y ((C.mem_backTrans_iff q' y).2 ⟨σ, hy_step⟩)
            exact ⟨hyS, q', hq', hy_step⟩
      · rintro ⟨_, q, hq, hstep⟩
        have hrel := hxy.symm.stepDet_rel σ
        rw [hstep] at hrel
        cases hx_step : C.stepDet x σ with
        | none => rw [hx_step] at hrel; exact nomatch hrel
        | some q' =>
          rw [hx_step] at hrel
          cases hrel with
          | some hqq' =>
            have hq' : q' ∈ target := (htarget_sat q q' hqq').1 hq
            have hxS : x ∈ S := hS q' hq' x ((C.mem_backTrans_iff q' x).2 ⟨σ, hx_step⟩)
            exact ⟨hxS, q', hq', hx_step⟩
    obtain ⟨hinv1, hcov1, href1⟩ :=
      refineBySetAux_invs C (preimageSet C S target σ) st st.part.blocks.length le_rfl
        u target hinv hcov hF_sat href
    exact ih (refineBySet C (preimageSet C S target σ) st) hinv1 hcov1 href1

/-- Border-sufficiency lemma: for `S = ⋃_{q ∈ target} B(q)`, refining by `F_σ` for all
`σ ∈ BORD_C(S)` ensures that block-equivalent states agree on `transTo _ τ target` for EVERY
symbol `τ ∈ Σ`. -/
private theorem transTo_iff_of_preimageSet_borders (C : Classifier α T)
    (target : Finset (Fin C.size)) (x y : Fin C.size) (τ : α)
    (hF : ∀ σ ∈ C.borders (target.biUnion C.backTrans),
      x ∈ preimageSet C (target.biUnion C.backTrans) target σ ↔
        y ∈ preimageSet C (target.biUnion C.backTrans) target σ) :
    transTo C x τ target ↔ transTo C y τ target := by
  set S := target.biUnion C.backTrans
  have hsubS : ∀ z : Fin C.size, transTo C z τ target → z ∈ S := by
    rintro z ⟨q, hq, hstep⟩
    exact Finset.mem_biUnion.2 ⟨q, hq, (C.mem_backTrans_iff q z).2 ⟨τ, hstep⟩⟩
  by_cases hSne : S.Nonempty
  · let φ : BorderFunc α Unit :=
      BorderFunc.ofFinset (C.borders S) (C.botChar_mem_borders hSne) (fun _ ↦ ())
    have hdom : φ.dom = C.borders S := BorderFunc.dom_ofFinset ..
    set σ₀ := φ.botBorder τ
    have hσ₀_mem : σ₀ ∈ C.borders S := hdom ▸ φ.botBorder_mem_dom τ
    have hchar : ∀ z : Fin C.size, transTo C z τ target ↔ z ∈ preimageSet C S target σ₀ := by
      intro z
      rw [mem_preimageSet_iff]
      by_cases hzS : z ∈ S
      · have heval := eval_botBorder_eq_of_dom_eq_borders C hdom hzS τ
        have hstep_eq : C.stepDet z σ₀ = C.stepDet z τ := by
          cases h1 : C.stepDet z σ₀ <;> cases h2 : C.stepDet z τ
          · rfl
          · rename_i q₂
            obtain ⟨d, hd, hsum⟩ := (stepDet_eq_some_iff C z q₂ τ).1 h2
            rw [← heval] at hd
            have := (stepDet_eq_some_iff C z q₂ σ₀).2 ⟨d, hd, hsum⟩
            rw [h1] at this; simp at this
          · rename_i q₁
            obtain ⟨d, hd, hsum⟩ := (stepDet_eq_some_iff C z q₁ σ₀).1 h1
            rw [heval] at hd
            have := (stepDet_eq_some_iff C z q₁ τ).2 ⟨d, hd, hsum⟩
            rw [h2] at this; simp at this
          · rename_i q₁ q₂
            obtain ⟨d, hd, hsum⟩ := (stepDet_eq_some_iff C z q₁ σ₀).1 h1
            rw [heval] at hd
            have := (stepDet_eq_some_iff C z q₁ τ).2 ⟨d, hd, hsum⟩
            rw [h2] at this
            exact this.symm
        simp only [hzS, true_and, transTo, hstep_eq]
      · constructor
        · intro htr; exact absurd (hsubS z htr) hzS
        · rintro ⟨hz, _⟩; exact absurd hz hzS
    rw [hchar x, hchar y]
    exact hF σ₀ hσ₀_mem
  · have hnot : ∀ z, ¬ transTo C z τ target := fun z htr ↦ hSne ⟨z, hsubS z htr⟩
    exact iff_of_false (hnot x) (hnot y)

/-- One outer iteration of Hopcroft's algorithm (`Def_hopcroft_algorithm`, steps 1–3) given
`st.unchecked = u :: rest`. -/
private noncomputable def hopcroftPopStep (C : Classifier α T) (st : HopcroftState C)
    (u : ℕ) (rest : List ℕ) (hun : st.unchecked = u :: rest) : HopcroftState C :=
  have hu : u < st.part.blocks.length :=
    st.unchecked_lt u (by rw [hun]; exact List.mem_cons_self ..)
  let target := st.part.blocks[u]
  let S := target.biUnion C.backTrans
  let bs := (C.borders S).sort (· ≤ ·)
  let st_pop : HopcroftState C :=
    { part := st.part
      unchecked := rest
      unchecked_nodup := (List.nodup_cons.1 (hun ▸ st.unchecked_nodup)).2
      unchecked_lt := fun v hv ↦ st.unchecked_lt v (by rw [hun]; exact List.mem_cons_of_mem _ hv) }
  refineByBorders C S target bs st_pop

private theorem hopcroftPopStep_measure (C : Classifier α T) (st : HopcroftState C)
    (u : ℕ) (rest : List ℕ) (hun : st.unchecked = u :: rest) :
    2 * (C.size - (hopcroftPopStep C st u rest hun).part.blocks.length) +
        (hopcroftPopStep C st u rest hun).unchecked.length <
      2 * (C.size - st.part.blocks.length) + st.unchecked.length := by
  have hu : u < st.part.blocks.length :=
    st.unchecked_lt u (by rw [hun]; exact List.mem_cons_self ..)
  let target := st.part.blocks[u]
  let S := target.biUnion C.backTrans
  let bs := (C.borders S).sort (· ≤ ·)
  let st_pop : HopcroftState C :=
    { part := st.part
      unchecked := rest
      unchecked_nodup := (List.nodup_cons.1 (hun ▸ st.unchecked_nodup)).2
      unchecked_lt := fun v hv ↦ st.unchecked_lt v (by rw [hun]; exact List.mem_cons_of_mem _ hv) }
  have hmeas := (refineByBorders_props C S target bs st_pop).2.1
  change 2 * (C.size - (refineByBorders C S target bs st_pop).part.blocks.length) +
      (refineByBorders C S target bs st_pop).unchecked.length <
    2 * (C.size - st.part.blocks.length) + st.unchecked.length
  have hst_len : st_pop.part.blocks.length = st.part.blocks.length := rfl
  have hst_un : st_pop.unchecked.length = rest.length := rfl
  rw [hst_len, hst_un] at hmeas
  rw [hun, List.length_cons]
  omega

private theorem hopcroftPopStep_invs (C : Classifier α T) (st : HopcroftState C)
    (u : ℕ) (rest : List ℕ) (hun : st.unchecked = u :: rest)
    (hinv : HopcroftInv C st.part st.unchecked)
    (href : RefinesStateEquiv C st.part)
    (htok : RespectsToken C st.part) :
    let st' := hopcroftPopStep C st u rest hun
    HopcroftInv C st'.part st'.unchecked ∧
    RefinesStateEquiv C st'.part ∧
    RespectsToken C st'.part := by
  have hu : u < st.part.blocks.length :=
    st.unchecked_lt u (by rw [hun]; exact List.mem_cons_self ..)
  set target := st.part.blocks[u]
  set S := target.biUnion C.backTrans
  set bs := (C.borders S).sort (· ≤ ·)
  let st_pop : HopcroftState C :=
    { part := st.part
      unchecked := rest
      unchecked_nodup := (List.nodup_cons.1 (hun ▸ st.unchecked_nodup)).2
      unchecked_lt := fun v hv ↦ st.unchecked_lt v (by rw [hun]; exact List.mem_cons_of_mem _ hv) }
  have hS : ∀ q ∈ target, ∀ j, j ∈ C.backTrans q → j ∈ S := fun q hq j hj ↦
    Finset.mem_biUnion.2 ⟨q, hq, hj⟩
  have htarget_sat : ∀ x y, C.StateEquiv x y → (x ∈ target ↔ y ∈ target) := by
    intro x y hxy
    have hsame := href x y hxy
    constructor
    · intro hx
      obtain ⟨k, hxk, hyk⟩ := hsame
      have hku : k = ⟨u, hu⟩ := st.part.eq_of_mem_blocks hxk hx
      simpa [hku, target] using hyk
    · intro hy
      obtain ⟨k, hxk, hyk⟩ := hsame
      have hku : k = ⟨u, hu⟩ := st.part.eq_of_mem_blocks hyk hy
      simpa [hku, target] using hxk
  have hcov0 : TargetCovered C target u st_pop.part st_pop.unchecked := by
    refine ⟨{u}, Finset.mem_singleton_self u,
      fun j hj ↦ by rw [Finset.mem_singleton.1 hj]; exact hu,
      fun j hj ↦ Or.inl (Finset.mem_singleton.1 hj), fun q ↦ ?_⟩
    constructor
    · intro hq; exact ⟨u, Finset.mem_singleton_self u, hu, hq⟩
    · rintro ⟨j, hj, _, hq⟩
      have hju : j = u := Finset.mem_singleton.1 hj
      subst hju
      exact hq
  have hinv0 : HopcroftInv C st_pop.part (u :: st_pop.unchecked) := by
    simpa [st_pop, hun] using hinv
  obtain ⟨hinv1, hcov1, href1⟩ :=
    refineByBorders_invs C S target bs st_pop u hS htarget_sat hinv0 hcov0 href
  obtain ⟨_, _, hsub1, _, hpure1⟩ := refineByBorders_props C S target bs st_pop
  set st' := refineByBorders C S target bs st_pop
  refine ⟨?_, href1, fun x y hxy ↦ htok x y (hsub1 x y hxy)⟩
  intro b x hx y hy τ hU'
  refine hinv1 b x hx y hy τ fun v hv hvlt ↦ ?_
  rcases List.mem_cons.1 hv with hvu | hv'
  · subst hvu
    obtain ⟨Tidx, huT, _, hTinU, hTiff⟩ := hcov1
    set K := Tidx.erase v
    have htarget_iff : transTo C x τ target ↔ transTo C y τ target := by
      refine transTo_iff_of_preimageSet_borders C target x y τ fun σ hσ ↦ ?_
      exact hpure1 σ ((Finset.mem_sort (· ≤ ·)).2 hσ) x y ⟨b, hx, hy⟩
    have hK_iff : (∃ j ∈ K, ∃ hj : j < st'.part.blocks.length,
        transTo C x τ st'.part.blocks[j]) ↔
      (∃ j ∈ K, ∃ hj : j < st'.part.blocks.length,
        transTo C y τ st'.part.blocks[j]) := by
      refine exists_congr fun j ↦ and_congr_right fun hjK ↦ exists_congr fun hjlt ↦ ?_
      have hjT : j ∈ Tidx := Finset.mem_of_mem_erase hjK
      have hjne : j ≠ v := (Finset.mem_erase.1 hjK).1
      rcases hTinU j hjT with rfl | hjU
      · exact absurd rfl hjne
      · exact hU' j hjU hjlt
    have hdecomp : ∀ z : Fin C.size,
        transTo C z τ st'.part.blocks[v] ↔
          transTo C z τ target ∧
          ¬ ∃ j ∈ K, ∃ hj : j < st'.part.blocks.length, transTo C z τ st'.part.blocks[j] := by
      intro z
      constructor
      · rintro ⟨q, hqv, hstep⟩
        refine ⟨⟨q, (hTiff q).2 ⟨v, huT, hvlt, hqv⟩, hstep⟩, ?_⟩
        rintro ⟨j, hjK, hjlt, q', hqj, hstep'⟩
        have heq : q = q' := Option.some_injective _ (hstep.symm.trans hstep')
        subst heq
        have hjne : j ≠ v := (Finset.mem_erase.1 hjK).1
        exact Finset.disjoint_left.1 (st'.part.disjoint_blocks hjlt hvlt hjne) hqj hqv
      · rintro ⟨⟨q, hq, hstep⟩, hnotK⟩
        obtain ⟨j, hjT, hjlt, hqj⟩ := (hTiff q).1 hq
        by_cases hjv : j = v
        · subst hjv
          exact ⟨q, hqj, hstep⟩
        · exact absurd ⟨j, Finset.mem_erase.2 ⟨hjv, hjT⟩, hjlt, q, hqj, hstep⟩ hnotK
    rw [hdecomp x, hdecomp y]
    exact and_congr htarget_iff (not_congr hK_iff)
  · exact hU' v hv' hvlt

/-- Main loop of Hopcroft's algorithm (`Def_hopcroft_algorithm`). -/
private noncomputable def hopcroftLoop (C : Classifier α T) (st : HopcroftState C) :
    StatePartition C :=
  match hun : st.unchecked with
  | [] => st.part
  | u :: rest => hopcroftLoop C (hopcroftPopStep C st u rest hun)
termination_by 2 * (C.size - st.part.blocks.length) + st.unchecked.length
decreasing_by
  exact hopcroftPopStep_measure C st u rest hun

private theorem hopcroftLoop_invs (C : Classifier α T) (st : HopcroftState C)
    (hinv : HopcroftInv C st.part st.unchecked)
    (href : RefinesStateEquiv C st.part)
    (htok : RespectsToken C st.part) :
    let P := hopcroftLoop C st
    HopcroftInv C P [] ∧ RefinesStateEquiv C P ∧ RespectsToken C P := by
  unfold hopcroftLoop
  split
  · rename_i hnil
    exact ⟨hnil ▸ hinv, href, htok⟩
  · rename_i u rest hun
    obtain ⟨hinv', href', htok'⟩ := hopcroftPopStep_invs C st u rest hun hinv href htok
    exact hopcroftLoop_invs C (hopcroftPopStep C st u rest hun) hinv' href' htok'
termination_by 2 * (C.size - st.part.blocks.length) + st.unchecked.length
decreasing_by
  exact hopcroftPopStep_measure C st _ _ _

/-- Initial Hopcroft worklist `(P, U)` built from initialization function `f` with
`U = (0, …, p - 1)` (`Def_hopcroft_algorithm`). -/
private noncomputable def hopcroftInit (C : Classifier α T) {β : Type*} (f : Fin C.size → β) :
    HopcroftState C :=
  let P := StatePartition.ofFun C f
  { part := P
    unchecked := List.range P.blocks.length
    unchecked_nodup := List.nodup_range
    unchecked_lt := fun _ hu ↦ List.mem_range.1 hu }

/-- The state partition computed by Hopcroft's algorithm (`Def_hopcroft_algorithm`) initialized
with function `f : Fin C.size → β`. -/
noncomputable def hopcroftPartition (C : Classifier α T) {β : Type*} (f : Fin C.size → β) :
    StatePartition C :=
  hopcroftLoop C (hopcroftInit C f)

/-- Main correctness theorem for Hopcroft's algorithm (`Def_hopcroft_algorithm`): for any
initialization function `f` whose fibers respect tokens and are refined by `StateEquiv`,
`C.hopcroftPartition f` computes the exact Myhill–Nerode equivalence `StateEquiv`. -/
theorem hopcroftPartition_sameBlock_iff (C : Classifier α T) {β : Type*} (f : Fin C.size → β)
    (htok : ∀ i j, f i = f j → C.token i = C.token j)
    (heq : ∀ i j, C.StateEquiv i j → f i = f j)
    (i j : Fin C.size) :
    (C.hopcroftPartition f).SameBlock i j ↔ C.StateEquiv i j := by
  have hinv0 : HopcroftInv C (hopcroftInit C f).part (hopcroftInit C f).unchecked := by
    intro b x hx y hy σ hU k
    exact hU k.val (List.mem_range.2 k.isLt) k.isLt
  have href0 : RefinesStateEquiv C (hopcroftInit C f).part := fun x y hxy ↦
    (StatePartition.sameBlock_ofFun_iff C f x y).2 (heq x y hxy)
  have htok0 : RespectsToken C (hopcroftInit C f).part := fun x y hxy ↦
    htok x y ((StatePartition.sameBlock_ofFun_iff C f x y).1 hxy)
  obtain ⟨hinvF, hrefF, htokF⟩ := hopcroftLoop_invs C (hopcroftInit C f) hinv0 href0 htok0
  set P := C.hopcroftPartition f
  have hcong : P.IsCongruence := by
    refine ⟨htokF, fun x y hxy σ ↦ ?_⟩
    obtain ⟨b, hx, hy⟩ := hxy
    have hall := hinvF b x hx y hy σ (fun _ hu ↦ nomatch hu)
    cases hx_step : C.stepDet x σ with
    | none =>
      cases hy_step : C.stepDet y σ with
      | none => exact Option.Rel.none
      | some qy =>
        exfalso
        have htr_y : transTo C y σ P.blocks[(P.indexOf qy).val] :=
          ⟨qy, P.mem_blocks_indexOf qy, hy_step⟩
        obtain ⟨qx, _, hx'⟩ := (hall (P.indexOf qy)).2 htr_y
        rw [hx_step] at hx'
        simp at hx'
    | some qx =>
      have htr_x : transTo C x σ P.blocks[(P.indexOf qx).val] :=
        ⟨qx, P.mem_blocks_indexOf qx, hx_step⟩
      obtain ⟨qy, hqy, hy_step⟩ := (hall (P.indexOf qx)).1 htr_x
      rw [hy_step]
      exact Option.Rel.some ⟨P.indexOf qx, P.mem_blocks_indexOf qx, hqy⟩
  exact ⟨fun h ↦ P.stateEquiv_of_isCongruence hcong h, fun h ↦ hrefF i j h⟩

/-- `C.hopcroftPartition f` is a congruence partition whenever `f` respects tokens and is refined
by `StateEquiv`. -/
theorem isCongruence_hopcroftPartition (C : Classifier α T) {β : Type*} (f : Fin C.size → β)
    (htok : ∀ i j, f i = f j → C.token i = C.token j)
    (heq : ∀ i j, C.StateEquiv i j → f i = f j) :
    (C.hopcroftPartition f).IsCongruence := by
  have hiff := hopcroftPartition_sameBlock_iff C f htok heq
  refine ⟨fun i j h ↦ (hiff i j |>.1 h).token_eq, fun i j h σ ↦ ?_⟩
  have hrel := (hiff i j |>.1 h).stepDet_rel σ
  cases hi : C.stepDet i σ <;> cases hj : C.stepDet j σ <;> simp only [hi, hj] at hrel
  · exact Option.Rel.none
  · exact nomatch hrel
  · exact nomatch hrel
  · cases hrel with
    | some h' => exact Option.Rel.some ((hiff _ _).2 h')

/-- Strategy 1 (`f(r) = t_r`) produces the exact `StateEquiv` partition. -/
theorem hopcroftPartition_token_sameBlock_iff (C : Classifier α T) (i j : Fin C.size) :
    (C.hopcroftPartition C.token).SameBlock i j ↔ C.StateEquiv i j :=
  hopcroftPartition_sameBlock_iff C C.token (fun _ _ h ↦ h) (fun _ _ h ↦ h.token_eq) i j

end HopcroftAlgorithm

end

end Classifier

end Papers.arxiv_2209_10313
