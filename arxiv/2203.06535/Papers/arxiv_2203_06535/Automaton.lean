module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Klíma, Jonatan Kolegar, "Well
   quasi-orders arising from finite ordered semigroups", arXiv:2203.06535,
   https://arxiv.org/abs/2203.06535. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2203_06535.Defs

import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Set
import Mathlib.Basic.Finite.Sigma
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Induction
import Mathlib.Data.Set.Finite.Basic

/-!
# The Automaton `𝒜_σ` and Periodic Word Reduction

This module formalizes Section 4 (`s:automaton`) of Ondřej Klíma and Jonatan Kolegar,
*Well Quasi-Orders Arising from Finite Ordered Semigroups* (`arXiv:2203.06535`), parameterized
over an arbitrary forbidden triple set `F ⊆ S × A × A` so that both the two-sided automaton
`𝒜_σ` (`F = {(s, a, a) | σ(a) ≤ s}`) and its one-sided variant (`main.tex:572-573`,
`F' = {(s, a, b) | σ(a) ≤ s}`) are handled uniformly.

## Main definitions

* `nonLetterFactors`, `nonLetterSuffixes`, `facSigma`, `sufSigma`: non-letter factors/suffixes
  and their triple images `Fac_σ(w)`, `Suf_σ(w)`.
* `IsCoherent`: coherent nonempty subsets of `S × A × A`.
* `badTriples`, `oneSidedBadTriples`: forbidden triple sets for two-sided and one-sided avoidance.
* `AutomatonStateFor`, `AutomatonState`, `stepFor`, `runListFor`, `runFor`, `automatonStep`,
  `automatonRun`: the deterministic incomplete automaton `𝒜_σ = (Q, A, δ, ι)`.
* `HasInfinitePathFor`, `HasInfinitePath`: existence of an infinite path from `ι`.
* `FinAutomatonState`, `finStepFor`, `reachableInSteps`: computable finite-set twin for decision
  procedures.

## Main results

* `automatonRun_isSome_iff_disjoint_facSigma` and `automatonRun_eq_some_sufSigma`:
  Lemma `l:automat`.
* `card_automatonStateFor_eq` and `card_automatonState_le`: exact state-count formula and
  exponential upper bound `|Q| ≤ |A| * 2^(|S| * |A|) + |A| + 1` (`main.tex:567-568`).
* `exists_avoiding_twoSidedLang_iff_periodic`: Corollary `cor:periodic-word`.
* `exists_avoiding_oneSidedLang_iff_periodic`: one-sided periodic word reduction
  (`main.tex:572-573`).
* `decidable_hasInfinitePath`: computable decision procedure for infinite paths in `𝒜_σ`.
-/

public section

namespace Papers.arxiv_2203_06535

/-! ### Non-Letter Factors, Suffixes, `Fac_σ`, and `Suf_σ` -/

section FacSuf

variable {A S : Type*} [Semigroup S]

/-- Non-letter factors `Fac(w) = { u ∈ A^+ \ A | ∃ p q ∈ A^*, w = p u q }` (`main.tex:462`). -/
def nonLetterFactors (w : FreeSemigroup A) : Set (FreeSemigroup A) :=
  { u : FreeSemigroup A | 2 ≤ u.length ∧ ∃ p q : List A, toList w = p ++ toList u ++ q }

/-- Non-letter suffixes `Suf(w) = { u ∈ A^+ \ A | ∃ p ∈ A^*, w = p u }` (`main.tex:463`). -/
def nonLetterSuffixes (w : FreeSemigroup A) : Set (FreeSemigroup A) :=
  { u : FreeSemigroup A | 2 ≤ u.length ∧ ∃ p : List A, toList w = p ++ toList u }

/-- Triple image `Fac_σ(w) = { (σ(u), f(u), ℓ(u)) | u ∈ Fac(w) }` (`main.tex:467`). -/
def facSigma (σ : FreeSemigroup A →ₙ* S) (w : FreeSemigroup A) : Set (S × A × A) :=
  { t | ∃ u ∈ nonLetterFactors w, t = (σ u, firstLetter u, lastLetter u) }

/-- Triple image `Suf_σ(w) = { (σ(u), f(u), ℓ(u)) | u ∈ Suf(w) }` (`main.tex:469`). -/
def sufSigma (σ : FreeSemigroup A →ₙ* S) (w : FreeSemigroup A) : Set (S × A × A) :=
  { t | ∃ u ∈ nonLetterSuffixes w, t = (σ u, firstLetter u, lastLetter u) }

/-- A subset `M ⊆ S × A × A` is *coherent* if it is nonempty and all elements share the same
third coordinate (`main.tex:472-474`). -/
def IsCoherent (M : Set (S × A × A)) : Prop :=
  M.Nonempty ∧ ∃ a : A, ∀ t ∈ M, t.2.2 = a

theorem nonLetterSuffixes_subset_nonLetterFactors (w : FreeSemigroup A) :
    nonLetterSuffixes w ⊆ nonLetterFactors w := by
  rintro u ⟨hlen, p, hp⟩
  exact ⟨hlen, p, [], by simpa using hp⟩

theorem sufSigma_subset_facSigma (σ : FreeSemigroup A →ₙ* S) (w : FreeSemigroup A) :
    sufSigma σ w ⊆ facSigma σ w := by
  rintro t ⟨u, hu, rfl⟩
  exact ⟨u, nonLetterSuffixes_subset_nonLetterFactors w hu, rfl⟩

theorem nonLetterFactors_of (a : A) : nonLetterFactors (FreeSemigroup.of a) = ∅ := by
  ext u
  simp only [nonLetterFactors, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hlen ⟨p, q, hpq⟩
  have h := congrArg List.length hpq
  simp only [toList_of, List.length_singleton, List.length_append, length_toList] at h
  omega

theorem nonLetterSuffixes_of (a : A) : nonLetterSuffixes (FreeSemigroup.of a) = ∅ := by
  ext u
  simp only [nonLetterSuffixes, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hlen ⟨p, hp⟩
  have h := congrArg List.length hp
  simp only [toList_of, List.length_singleton, List.length_append, length_toList] at h
  omega

theorem facSigma_of (σ : FreeSemigroup A →ₙ* S) (a : A) :
    facSigma σ (FreeSemigroup.of a) = ∅ := by
  ext t
  simp [facSigma, nonLetterFactors_of]

theorem sufSigma_of (σ : FreeSemigroup A →ₙ* S) (a : A) :
    sufSigma σ (FreeSemigroup.of a) = ∅ := by
  ext t
  simp [sufSigma, nonLetterSuffixes_of]

theorem lastLetter_eq_of_mem_nonLetterSuffixes {w u : FreeSemigroup A}
    (hu : u ∈ nonLetterSuffixes w) : lastLetter u = lastLetter w := by
  obtain ⟨_, p, hp⟩ := hu
  simp only [lastLetter_eq_getLast, hp]
  exact (List.getLast_append_of_ne_nil _ (toList_ne_nil u)).symm

theorem sufSigma_last_eq (σ : FreeSemigroup A →ₙ* S) (w : FreeSemigroup A)
    {t : S × A × A} (ht : t ∈ sufSigma σ w) : t.2.2 = lastLetter w := by
  obtain ⟨u, hu, rfl⟩ := ht
  exact lastLetter_eq_of_mem_nonLetterSuffixes hu

theorem sufSigma_nonempty_of_two_le (σ : FreeSemigroup A →ₙ* S) {w : FreeSemigroup A}
    (hw : 2 ≤ w.length) : (sufSigma σ w).Nonempty :=
  ⟨(σ w, firstLetter w, lastLetter w), w, ⟨hw, [], by simp⟩, rfl⟩

/-- Membership characterization of `facSigma`. -/
theorem mem_facSigma_iff (σ : FreeSemigroup A →ₙ* S) (w : FreeSemigroup A) (t : S × A × A) :
    t ∈ facSigma σ w ↔ ∃ u ∈ nonLetterFactors w, t = (σ u, firstLetter u, lastLetter u) := by
  rfl

/-- Membership characterization of `sufSigma`. -/
theorem mem_sufSigma_iff (σ : FreeSemigroup A →ₙ* S) (w : FreeSemigroup A) (t : S × A × A) :
    t ∈ sufSigma σ w ↔ ∃ u ∈ nonLetterSuffixes w, t = (σ u, firstLetter u, lastLetter u) := by
  rfl

/-- The transition set `M * a` (`main.tex:514`) for a coherent subset `M` with last letter `c`. -/
def extendSet (σ : FreeSemigroup A →ₙ* S) (M : Set (S × A × A)) (c a : A) :
    Set (S × A × A) :=
  { t | (∃ s b c', (s, b, c') ∈ M ∧ t = (s * σ (FreeSemigroup.of a), b, a)) ∨
        t = (σ (FreeSemigroup.of c * FreeSemigroup.of a), c, a) }

theorem extendSet_nonempty (σ : FreeSemigroup A →ₙ* S) (M : Set (S × A × A)) (c a : A) :
    (extendSet σ M c a).Nonempty :=
  ⟨(σ (FreeSemigroup.of c * FreeSemigroup.of a), c, a), Or.inr rfl⟩

theorem extendSet_last_eq (σ : FreeSemigroup A →ₙ* S) (M : Set (S × A × A)) (c a : A)
    {t : S × A × A} (ht : t ∈ extendSet σ M c a) : t.2.2 = a := by
  rcases ht with ⟨_, _, _, _, rfl⟩ | rfl <;> rfl

private theorem toList_eq_dropLast_append_lastLetter (u : FreeSemigroup A) :
    toList u = (toList u).dropLast ++ [lastLetter u] :=
  (List.dropLast_append_getLast (toList_ne_nil u)).symm

theorem sufSigma_of_mul_of (σ : FreeSemigroup A →ₙ* S) (b a : A) :
    sufSigma σ (FreeSemigroup.of b * FreeSemigroup.of a) =
      {(σ (FreeSemigroup.of b * FreeSemigroup.of a), b, a)} := by
  ext t
  constructor
  · rintro ⟨v, ⟨hv_len, p, hp⟩, rfl⟩
    have hlen := congrArg List.length hp
    simp only [toList_mul, toList_of, List.length_append, List.length_singleton,
      length_toList] at hlen
    have hp_nil : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp_nil
    simp only [List.nil_append] at hp
    have hv : v = FreeSemigroup.of b * FreeSemigroup.of a := toList_injective hp.symm
    subst hv
    simp
  · rintro rfl
    refine ⟨FreeSemigroup.of b * FreeSemigroup.of a, ?_, by simp⟩
    exact ⟨by simp [FreeSemigroup.length_mul], [], by simp⟩

theorem sufSigma_mul_of (σ : FreeSemigroup A →ₙ* S) (u : FreeSemigroup A) (a : A) :
    sufSigma σ (u * FreeSemigroup.of a) = extendSet σ (sufSigma σ u) (lastLetter u) a := by
  ext t
  constructor
  · rintro ⟨v, ⟨hv_len, p, hp⟩, rfl⟩
    have hv_eq : toList v = (toList v).dropLast ++ [lastLetter v] :=
      toList_eq_dropLast_append_lastLetter v
    have hlast_v : lastLetter v = a := by
      have := lastLetter_eq_of_mem_nonLetterSuffixes ⟨hv_len, p, hp⟩
      simpa using this
    rw [toList_mul, toList_of, hv_eq, hlast_v, ← List.append_assoc] at hp
    have hu_eq : toList u = p ++ (toList v).dropLast := (List.append_inj_left' hp rfl)
    have hdl_ne : (toList v).dropLast ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hv_eq
      rw [hnil] at hlen
      simp only [length_toList, List.nil_append, List.length_singleton] at hlen
      omega
    let v' : FreeSemigroup A := ofList (toList v).dropLast hdl_ne
    have hv_split : v = v' * FreeSemigroup.of a := by
      apply toList_injective
      rw [toList_mul, toList_of, toList_ofList, ← hlast_v]
      exact hv_eq
    have hv'_len : v'.length = v.length - 1 := by
      have h1 : (toList v').length = (toList v).dropLast.length := by
        rw [toList_ofList]
      simp only [length_toList, List.length_dropLast] at h1
      exact h1
    by_cases hv'_ge : 2 ≤ v'.length
    · refine Or.inl ⟨σ v', firstLetter v', lastLetter v', ?_, ?_⟩
      · refine ⟨v', ⟨hv'_ge, p, ?_⟩, rfl⟩
        rw [toList_ofList]
        exact hu_eq
      · rw [hv_split, map_mul, firstLetter_mul, lastLetter_mul, lastLetter_of]
    · have hv'_one : v'.length = 1 := by
        have : 1 ≤ v'.length := Nat.succ_le_succ (Nat.zero_le _)
        omega
      cases hv'_mk : v' with
      | mk c tl =>
        have htl : tl = [] := by
          rw [hv'_mk] at hv'_one
          simp only [FreeSemigroup.length, Nat.add_eq_right] at hv'_one
          exact List.eq_nil_of_length_eq_zero hv'_one
        subst htl
        have hv'_of : v' = FreeSemigroup.of c := hv'_mk
        have hc : c = lastLetter u := by
          have hdl_c : (toList v).dropLast = [c] := by
            have := congrArg toList hv'_of
            simpa [v'] using this
          have h1 : toList u = p ++ [c] := by rw [hu_eq, hdl_c]
          simp [lastLetter_eq_getLast, h1]
        subst hc
        refine Or.inr ?_
        rw [hv_split, hv'_of, firstLetter_mul, firstLetter_of, lastLetter_mul, lastLetter_of]
  · rintro (⟨s, b, c', ⟨v', ⟨hv'_len, p, hp⟩, htrip⟩, rfl⟩ | rfl)
    · injection htrip with hs hbc
      injection hbc with hb hc'
      subst hs; subst hb
      refine ⟨v' * FreeSemigroup.of a, ?_, ?_⟩
      · refine ⟨?_, p, ?_⟩
        · simp only [FreeSemigroup.length_mul, FreeSemigroup.length_of]
          omega
        · rw [toList_mul, toList_of, hp, List.append_assoc, toList_mul, toList_of]
      · simp [map_mul]
    · refine ⟨FreeSemigroup.of (lastLetter u) * FreeSemigroup.of a, ?_, by simp⟩
      refine ⟨by simp [FreeSemigroup.length_mul], (toList u).dropLast, ?_⟩
      rw [toList_mul, toList_of, toList_mul, toList_of, toList_of]
      conv_lhs => rw [toList_eq_dropLast_append_lastLetter u]
      rw [List.append_assoc]

theorem facSigma_mul_of (σ : FreeSemigroup A →ₙ* S) (u : FreeSemigroup A) (a : A) :
    facSigma σ (u * FreeSemigroup.of a) = facSigma σ u ∪ sufSigma σ (u * FreeSemigroup.of a) := by
  ext t
  constructor
  · rintro ⟨v, ⟨hv_len, p, q, hpq⟩, rfl⟩
    cases q using List.reverseRecOn with
    | nil =>
      refine Or.inr ⟨v, ⟨hv_len, p, ?_⟩, rfl⟩
      simpa using hpq
    | append_singleton q' c =>
      refine Or.inl ⟨v, ⟨hv_len, p, q', ?_⟩, rfl⟩
      rw [toList_mul, toList_of, ← List.append_assoc] at hpq
      exact List.append_inj_left' hpq rfl
  · rintro (⟨v, ⟨hv_len, p, q, hpq⟩, rfl⟩ | ht)
    · refine ⟨v, ⟨hv_len, p, q ++ [a], ?_⟩, rfl⟩
      rw [toList_mul, toList_of, hpq, List.append_assoc, List.append_assoc]
    · exact sufSigma_subset_facSigma σ (u * FreeSemigroup.of a) ht

end FacSuf

/-! ### Forbidden Triples and the Automaton `𝒜_σ` -/

section AutomatonDef

variable {A S : Type*} [Semigroup S]

/-- The forbidden triple set `F = {(s, a, a) | σ(a) ≤ s}` (`main.tex:483`) for the two-sided
language `L_σ`. -/
def badTriples [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) : Set (S × A × A) :=
  { t | t.2.1 = t.2.2 ∧ σ (FreeSemigroup.of t.2.1) ≤ t.1 }

/-- Membership characterization of `badTriples`. -/
theorem mem_badTriples_iff [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) (t : S × A × A) :
    t ∈ badTriples σ ↔ t.2.1 = t.2.2 ∧ σ (FreeSemigroup.of t.2.1) ≤ t.1 := by rfl

/-- The forbidden triple set `F' = {(s, a, b) | σ(a) ≤ s}` for the one-sided language
`oneSidedLang σ` (`main.tex:572-573`). -/
def oneSidedBadTriples [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) : Set (S × A × A) :=
  { t | σ (FreeSemigroup.of t.2.1) ≤ t.1 }

/-- The language of words of length `≥ 2` whose triple `(σ(w), f(w), ℓ(w))` lies in `F`. -/
def langOfForbidden (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) : Set (List A) :=
  { u | ∃ w : FreeSemigroup A, 2 ≤ w.length ∧ u = toList w ∧
      (σ w, firstLetter w, lastLetter w) ∈ F }

theorem langOfForbidden_badTriples [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) :
    langOfForbidden σ (badTriples σ) = twoSidedLang σ := by
  ext u
  rw [mem_twoSidedLang_iff]
  rfl

theorem langOfForbidden_oneSidedBadTriples [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) :
    langOfForbidden σ (oneSidedBadTriples σ) = oneSidedLang σ := by
  ext u
  rw [mem_oneSidedLang_iff]
  rfl

/-- State space `Q = {ι} ⊎ Ā ⊎ 𝒫` of the deterministic incomplete automaton parameterized by
forbidden triple set `F ⊆ S × A × A` (`main.tex:511-513`). -/
inductive AutomatonStateFor (A S : Type*) (F : Set (S × A × A)) : Type _
  | init
  | letter (a : A)
  | coherent (M : Set (S × A × A)) (a : A)
      (hne : M.Nonempty) (hdisj : Disjoint M F) (hcoh : ∀ t ∈ M, t.2.2 = a)

/-- State space of the paper's automaton `𝒜_σ` (`F = badTriples σ`). -/
abbrev AutomatonState [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) :=
  AutomatonStateFor A S (badTriples σ)

/-- Partial transition function `δ : Q × A → Option Q` for forbidden triple set `F`
(`main.tex:514-519`). -/
noncomputable def stepFor (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) :
    AutomatonStateFor A S F → A → Option (AutomatonStateFor A S F)
  | .init, a => some (.letter a)
  | .letter b, a =>
    let M : Set (S × A × A) := {(σ (FreeSemigroup.of b * FreeSemigroup.of a), b, a)}
    have : Decidable (Disjoint M F) := Classical.dec _
    if h : Disjoint M F then
      some (.coherent M a (Set.singleton_nonempty _) h
        (fun _ ht ↦ by simp only [M, Set.mem_singleton_iff] at ht; rw [ht]))
    else none
  | .coherent M c _ _ _, a =>
    let M' := extendSet σ M c a
    have : Decidable (Disjoint M' F) := Classical.dec _
    if h : Disjoint M' F then
      some (.coherent M' a (extendSet_nonempty σ M c a) h
        (fun _ ht ↦ extendSet_last_eq σ M c a ht))
    else none

/-- Transition function `δ` of the paper's automaton `𝒜_σ`. -/
noncomputable abbrev automatonStep [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) :=
  stepFor σ (badTriples σ)

/-- Extension of `stepFor` to words in `List A` (`A^*`). -/
noncomputable def runListFor (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) : List A → Option (AutomatonStateFor A S F)
  | [] => some q
  | a :: w => (stepFor σ F q a).bind fun q' ↦ runListFor σ F q' w

/-- Extension of `stepFor` to nonempty words in `FreeSemigroup A` (`A^+`, `main.tex:520`). -/
noncomputable def runFor (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) (w : FreeSemigroup A) : Option (AutomatonStateFor A S F) :=
  runListFor σ F q (toList w)

/-- Unfolding identity for `runFor` in terms of `runListFor`. -/
theorem runFor_eq_runListFor (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) (w : FreeSemigroup A) :
    runFor σ F q w = runListFor σ F q (toList w) := by rfl

/-- Transition from the initial state `ι` on a single letter `a`. -/
theorem stepFor_init (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) (a : A) :
    stepFor σ F .init a = some (.letter a) := by rfl

/-- Extended transition function `δ : Q × A^+ → Option Q` of `𝒜_σ`. -/
noncomputable abbrev automatonRun [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) :=
  runFor σ (badTriples σ)

/-- Characterization of `automatonRun` in terms of `runFor`. -/
theorem automatonRun_eq_runFor [PartialOrder S] (σ : FreeSemigroup A →ₙ* S)
    (q : AutomatonState σ) (w : FreeSemigroup A) :
    automatonRun σ q w = runFor σ (badTriples σ) q w := by rfl

theorem runListFor_nil (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) : runListFor σ F q [] = some q := by rfl

theorem runListFor_cons (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) (a : A) (w : List A) :
    runListFor σ F q (a :: w) = (stepFor σ F q a).bind fun q' ↦ runListFor σ F q' w := by rfl

theorem runListFor_append (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) (u v : List A) :
    runListFor σ F q (u ++ v) = (runListFor σ F q u).bind fun q' ↦ runListFor σ F q' v := by
  induction u generalizing q with
  | nil => simp [runListFor]
  | cons a u ih =>
    simp only [List.cons_append, runListFor_cons]
    cases h : stepFor σ F q a with
    | none => rfl
    | some q' => exact ih q'

theorem runListFor_singleton (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) (a : A) :
    runListFor σ F q [a] = stepFor σ F q a := by
  cases h : stepFor σ F q a <;> simp [runListFor, h]

theorem runFor_mul (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) (u v : FreeSemigroup A) :
    runFor σ F q (u * v) = (runFor σ F q u).bind fun q' ↦ runFor σ F q' v := by
  simp [runFor, toList_mul, runListFor_append]

theorem runFor_of (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) (a : A) :
    runFor σ F q (FreeSemigroup.of a) = stepFor σ F q a := by
  simp [runFor, runListFor_singleton]

theorem runListFor_isSome_of_append {σ : FreeSemigroup A →ₙ* S} {F : Set (S × A × A)}
    {q : AutomatonStateFor A S F} {u v : List A}
    (h : (runListFor σ F q (u ++ v)).isSome) : (runListFor σ F q u).isSome := by
  rw [runListFor_append] at h
  cases hu : runListFor σ F q u with
  | none => simp [hu] at h
  | some _ => rfl

/-- Underlying subset `M` of a coherent state (and `∅` on `init`/`letter`). -/
def stateSubset {F : Set (S × A × A)} : AutomatonStateFor A S F → Set (S × A × A)
  | .init => ∅
  | .letter _ => ∅
  | .coherent M _ _ _ _ => M

omit [Semigroup S] in
/-- Underlying subset of a coherent state is `M`. -/
theorem stateSubset_coherent {F : Set (S × A × A)} (M : Set (S × A × A)) (a : A)
    (hne : M.Nonempty) (hdisj : Disjoint M F) (hcoh : ∀ t ∈ M, t.2.2 = a) :
    stateSubset (AutomatonStateFor.coherent (F := F) M a hne hdisj hcoh) = M := by rfl

omit [Semigroup S] in
theorem coherent_eq_iff {F : Set (S × A × A)}
    {M₁ M₂ : Set (S × A × A)} {a₁ a₂ : A}
    {hne₁ hdisj₁ hcoh₁ hne₂ hdisj₂ hcoh₂} :
    AutomatonStateFor.coherent (F := F) M₁ a₁ hne₁ hdisj₁ hcoh₁ =
      AutomatonStateFor.coherent M₂ a₂ hne₂ hdisj₂ hcoh₂ ↔ M₁ = M₂ := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    obtain ⟨t, ht⟩ := hne₁
    have ha : a₁ = a₂ := (hcoh₁ t ht).symm.trans (hcoh₂ t ht)
    subst ha
    rfl

/-- General form of **Lemma `l:automat`** (`main.tex:524-533`) for any forbidden set `F`. -/
theorem runFor_spec (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) (w : FreeSemigroup A) :
    ((runFor σ F .init w).isSome ↔ Disjoint (facSigma σ w) F) ∧
    (∀ q, runFor σ F .init w = some q →
      (w.length = 1 → q = .letter (lastLetter w)) ∧
      (2 ≤ w.length →
        ∃ (hne : (sufSigma σ w).Nonempty) (hdisj : Disjoint (sufSigma σ w) F)
          (hcoh : ∀ t ∈ sufSigma σ w, t.2.2 = lastLetter w),
          q = .coherent (sufSigma σ w) (lastLetter w) hne hdisj hcoh)) := by
  classical
  have hind : ∀ l : List A, ∀ hl : l ≠ [],
      let w := ofList l hl
      ((runFor σ F .init w).isSome ↔ Disjoint (facSigma σ w) F) ∧
      (∀ q, runFor σ F .init w = some q →
        (w.length = 1 → q = .letter (lastLetter w)) ∧
        (2 ≤ w.length →
          ∃ (hne : (sufSigma σ w).Nonempty) (hdisj : Disjoint (sufSigma σ w) F)
            (hcoh : ∀ t ∈ sufSigma σ w, t.2.2 = lastLetter w),
            q = .coherent (sufSigma σ w) (lastLetter w) hne hdisj hcoh)) := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro hl; exact absurd rfl hl
    | append_singleton u a ih =>
      intro hl
      cases u with
      | nil =>
        have hw1 : ofList ([] ++ [a]) hl = FreeSemigroup.of a := rfl
        dsimp only
        rw [hw1, runFor_of, stepFor, facSigma_of]
        refine ⟨by simp, fun q hq ↦ ?_⟩
        injection hq with hq'
        subst hq'
        exact ⟨fun _ ↦ rfl, fun h2 ↦ by simp [FreeSemigroup.length] at h2⟩
      | cons b tl =>
        have hu_ne : b :: tl ≠ [] := List.cons_ne_nil b tl
        let u' : FreeSemigroup A := ofList (b :: tl) hu_ne
        have hw_eq : ofList ((b :: tl) ++ [a]) hl = u' * FreeSemigroup.of a := by
          apply toList_injective
          simp [u']
        dsimp only
        rw [hw_eq, runFor_mul, facSigma_mul_of]
        simp only [runFor_of]
        obtain ⟨ih_dom, ih_val⟩ := ih hu_ne
        have hw_len2 : 2 ≤ (u' * FreeSemigroup.of a).length := by
          simp only [FreeSemigroup.length_mul, FreeSemigroup.length_of]
          have : 1 ≤ u'.length := Nat.succ_le_succ (Nat.zero_le _)
          omega
        cases tl with
        | nil =>
          have hu'_of : u' = FreeSemigroup.of b := rfl
          rw [hu'_of]
          rw [runFor_of, stepFor, Option.bind_some, facSigma_of, Set.empty_union,
            sufSigma_of_mul_of]
          unfold stepFor
          dsimp only
          simp only [lastLetter_mul, lastLetter_of]
          split_ifs with hdisj
          · refine ⟨by simp only [Option.isSome_some, true_iff]; exact hdisj, fun q hq ↦ ?_⟩
            injection hq with hq'
            subst hq'
            refine ⟨fun h1 ↦ by simp [FreeSemigroup.length_mul] at h1, fun _ ↦ ?_⟩
            exact ⟨Set.singleton_nonempty _, hdisj,
              fun _ ht ↦ by simp only [Set.mem_singleton_iff] at ht; rw [ht], rfl⟩
          · refine ⟨by simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hdisj,
              fun q hq ↦ by simp at hq⟩
        | cons c tl' =>
          have hu'_ge2 : 2 ≤ u'.length := by rw [← length_toList]; simp [u']
          rw [sufSigma_mul_of σ u' a]
          cases hru : runFor σ F .init u' with
          | none =>
            have hnot : ¬Disjoint (facSigma σ u') F := by
              rw [← ih_dom, hru]
              simp
            refine ⟨?_, fun q hq ↦ by rw [Option.bind_none] at hq; cases hq⟩
            simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff,
              Set.disjoint_union_left]
            intro h
            exact hnot h.1
          | some q₀ =>
            have hfac_u : Disjoint (facSigma σ u') F :=
              ih_dom.mp (by change (runFor σ F .init u').isSome = true; rw [hru]; rfl)
            obtain ⟨_, hq₀_ge⟩ := ih_val q₀ hru
            obtain ⟨hne₀, hdisj₀, hcoh₀, rfl⟩ := hq₀_ge hu'_ge2
            simp only [Option.bind_some, Set.disjoint_union_left, hfac_u, true_and,
              lastLetter_mul, lastLetter_of]
            unfold stepFor
            dsimp only
            split_ifs with hdisj
            · refine ⟨by simp only [Option.isSome_some, true_iff]; exact hdisj, fun q hq ↦ ?_⟩
              injection hq with hq'
              subst hq'
              refine ⟨fun h1 ↦ by omega, fun _ ↦ ?_⟩
              exact ⟨extendSet_nonempty σ (sufSigma σ u') (lastLetter u') a, hdisj,
                fun _ ht ↦ extendSet_last_eq σ (sufSigma σ u') (lastLetter u') a ht, rfl⟩
            · refine ⟨by simp only [Option.isSome_none, Bool.false_eq_true, false_iff]; exact hdisj,
                fun q hq ↦ by simp at hq⟩
  simpa [ofList_toList] using hind (toList w) (toList_ne_nil w)

/-- **Lemma `l:automat`** (`main.tex:524-533`), Part 1: for every `w ∈ A^+ \ A`, `δ(ι, w)` is
defined in `𝒜_σ` iff `Fac_σ(w)` is disjoint from `F`. -/
theorem automatonRun_isSome_iff_disjoint_facSigma [PartialOrder S]
    (σ : FreeSemigroup A →ₙ* S) (w : FreeSemigroup A) :
    (automatonRun σ .init w).isSome ↔ Disjoint (facSigma σ w) (badTriples σ) :=
  (runFor_spec σ (badTriples σ) w).1

/-- **Lemma `l:automat`** (`main.tex:524-533`), Part 2: whenever `w ∈ A^+ \ A` and `δ(ι, w)` is
defined in `𝒜_σ`, the resulting state represents `Suf_σ(w)`. -/
theorem automatonRun_eq_some_sufSigma [PartialOrder S]
    (σ : FreeSemigroup A →ₙ* S) {w : FreeSemigroup A} (hw : 2 ≤ w.length)
    {q : AutomatonState σ} (hq : automatonRun σ .init w = some q) :
    stateSubset q = sufSigma σ w := by
  obtain ⟨_, _, _, rfl⟩ := ((runFor_spec σ (badTriples σ) w).2 q hq).2 hw
  rfl

/-- A state `q` is reachable from `ι` if some finite word leads from `ι` to `q`. -/
def IsReachableStateFor (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) : Prop :=
  ∃ w : List A, runListFor σ F .init w = some q

/-- Characterization of `IsReachableStateFor`. -/
theorem isReachableStateFor_iff (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (q : AutomatonStateFor A S F) :
    IsReachableStateFor σ F q ↔ ∃ w : List A, runListFor σ F .init w = some q := by rfl

/-- Existence of an infinite path starting in the initial state `ι` (`main.tex:540-542`). -/
def HasInfinitePathFor (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) : Prop :=
  ∃ (q : ℕ → AutomatonStateFor A S F) (v : Cslib.ωSequence A),
    q 0 = .init ∧ ∀ n : ℕ, stepFor σ F (q n) (v n) = some (q (n + 1))

/-- Existence of an infinite path starting in `ι` in the paper's automaton `𝒜_σ`. -/
abbrev HasInfinitePath [PartialOrder S] (σ : FreeSemigroup A →ₙ* S) : Prop :=
  HasInfinitePathFor σ (badTriples σ)

private theorem omega_take_succ_append (v : Cslib.ωSequence A) (n : ℕ) :
    v.take (n + 1) = v.take n ++ [v n] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi : i < n + 1 := by simpa using hi₁
    have hL : (v.take (n + 1))[i] = v i := by
      have hq := Cslib.ωSequence.getElem?_take (s := v) hi
      rw [List.getElem?_eq_getElem hi₁, Option.some.injEq] at hq
      exact hq
    rw [hL]
    by_cases hin : i < n
    · rw [List.getElem_append_left (by simpa using hin)]
      have hq := Cslib.ωSequence.getElem?_take (s := v) hin
      rw [List.getElem?_eq_getElem (by simpa using hin), Option.some.injEq] at hq
      exact hq.symm
    · have hieq : i = n := by omega
      subst hieq
      rw [List.getElem_append_right (by simp)]
      simp

theorem hasInfinitePathFor_iff_exists_omega (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) :
    HasInfinitePathFor σ F ↔
      ∃ v : Cslib.ωSequence A, ∀ n : ℕ, (runListFor σ F .init (v.take n)).isSome := by
  constructor
  · rintro ⟨q, v, hq0, hstep⟩
    refine ⟨v, fun n ↦ ?_⟩
    have hrun : runListFor σ F .init (v.take n) = some (q n) := by
      induction n with
      | zero => simp [hq0, runListFor]
      | succ n ih =>
        rw [omega_take_succ_append, runListFor_append, ih, Option.bind_some,
          runListFor_singleton, hstep n]
    simp [hrun]
  · rintro ⟨v, hv⟩
    let q : ℕ → AutomatonStateFor A S F := fun n ↦ (runListFor σ F .init (v.take n)).get (hv n)
    refine ⟨q, v, ?_, fun n ↦ ?_⟩
    · simp [q, runListFor]
    · have h1 : runListFor σ F .init (v.take n) = some (q n) := (Option.some_get (hv n)).symm
      have h2 : runListFor σ F .init (v.take (n + 1)) = some (q (n + 1)) :=
        (Option.some_get (hv (n + 1))).symm
      rw [omega_take_succ_append, runListFor_append, h1, Option.bind_some,
        runListFor_singleton] at h2
      exact h2

end AutomatonDef

/-! ### Cardinality and Finiteness of `AutomatonStateFor` (`main.tex:567-568`) -/

section StateCount

/-- Canonical bijection decomposing `AutomatonStateFor A S F` into `Unit ⊕ A ⊕ 𝒫`, where `𝒫` is
indexed by `a : A` and nonempty subsets of `{ x : S × A | (x.1, x.2, a) ∉ F }`. -/
noncomputable def automatonStateEquiv (A S : Type*) (F : Set (S × A × A)) :
    AutomatonStateFor A S F ≃
      Unit ⊕ A ⊕
        Σ a : A, { P : Set { x : S × A // (x.1, x.2, a) ∉ F } // P.Nonempty } where
  toFun
    | .init => Sum.inl ()
    | .letter a => Sum.inr (Sum.inl a)
    | .coherent M a hne hdisj hcoh =>
      let P : Set { x : S × A // (x.1, x.2, a) ∉ F } := { x | (x.val.1, x.val.2, a) ∈ M }
      have hPne : P.Nonempty := by
        obtain ⟨⟨s, b, c⟩, ht⟩ := hne
        have hc : c = a := hcoh (s, b, c) ht
        subst hc
        have hnotF : (s, b, c) ∉ F := Set.disjoint_left.mp hdisj ht
        exact ⟨⟨(s, b), hnotF⟩, ht⟩
      Sum.inr (Sum.inr ⟨a, ⟨P, hPne⟩⟩)
  invFun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl a) => .letter a
    | Sum.inr (Sum.inr ⟨a, ⟨P, hPne⟩⟩) =>
      let M : Set (S × A × A) :=
        { t | ∃ h : (t.1, t.2.1, a) ∉ F, t.2.2 = a ∧ (⟨(t.1, t.2.1), h⟩ : _) ∈ P }
      have hMne : M.Nonempty := by
        obtain ⟨⟨⟨s, b⟩, hnotF⟩, hx⟩ := hPne
        exact ⟨(s, b, a), hnotF, rfl, hx⟩
      have hMdisj : Disjoint M F := by
        rw [Set.disjoint_left]
        rintro ⟨s, b, c⟩ ⟨hnotF, hc, _⟩ hF
        dsimp only at hc
        subst hc
        exact hnotF hF
      .coherent M a hMne hMdisj (fun _ ⟨_, hc, _⟩ ↦ hc)
  left_inv q := by
    cases q with
    | init => rfl
    | letter a => rfl
    | coherent M a hne hdisj hcoh =>
      rw [coherent_eq_iff]
      ext ⟨s, b, c⟩
      constructor
      · rintro ⟨_, hc, hM⟩
        dsimp only at hc
        subst hc
        exact hM
      · intro hM
        have hc : c = a := hcoh (s, b, c) hM
        subst hc
        exact ⟨Set.disjoint_left.mp hdisj hM, rfl, hM⟩
  right_inv x := by
    rcases x with ⟨⟩ | a | ⟨a, ⟨P, hPne⟩⟩
    · rfl
    · rfl
    · simp only [Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, Subtype.mk.injEq]
      ext ⟨⟨s, b⟩, hnotF⟩
      simp [hnotF]

theorem finite_automatonStateFor {A S : Type*} [Finite A] [Finite S] (F : Set (S × A × A)) :
    Finite (AutomatonStateFor A S F) := by
  have : ∀ a : A, Finite { P : Set { x : S × A // (x.1, x.2, a) ∉ F } // P.Nonempty } :=
    fun _ ↦ inferInstance
  have : Finite (Σ a : A, { P : Set { x : S × A // (x.1, x.2, a) ∉ F } // P.Nonempty }) :=
    inferInstance
  have : Finite (Unit ⊕ A ⊕
      Σ a : A, { P : Set { x : S × A // (x.1, x.2, a) ∉ F } // P.Nonempty }) := inferInstance
  exact Finite.of_equiv _ (automatonStateEquiv A S F).symm

/-- Exact state count of `AutomatonStateFor A S F` (`main.tex:1003-1006`). -/
theorem card_automatonStateFor_eq {A S : Type*} [Fintype A] [Fintype S] (F : Set (S × A × A))
    [DecidablePred (· ∈ F)] [Fintype (AutomatonStateFor A S F)] :
    Fintype.card (AutomatonStateFor A S F) =
      1 + Fintype.card A +
        ∑ a : A, (2 ^ (Fintype.card { x : S × A // (x.1, x.2, a) ∉ F }) - 1) := by
  classical
  have : ∀ a : A, Fintype { P : Set { x : S × A // (x.1, x.2, a) ∉ F } // P.Nonempty } :=
    fun _ ↦ inferInstance
  have heq := Fintype.card_congr (automatonStateEquiv A S F)
  rw [heq, Fintype.card_sum, Fintype.card_unit, Fintype.card_sum, Fintype.card_sigma,
    ← add_assoc]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  let T := { x : S × A // (x.1, x.2, a) ∉ F }
  have hcard_ne : Fintype.card { P : Set T // P.Nonempty } = Fintype.card (Set T) - 1 := by
    have h := Fintype.card_subtype_compl (fun P : Set T ↦ P = ∅)
    have h1 : Fintype.card { P : Set T // P = ∅ } = 1 := by
      rw [Fintype.card_subtype_eq]
    have heqv : { P : Set T // P.Nonempty } ≃ { P : Set T // P ≠ ∅ } :=
      Equiv.subtypeEquivRight (fun P ↦ Set.nonempty_iff_ne_empty)
    rw [Fintype.card_congr heqv, h, h1]
  rw [hcard_ne, Fintype.card_set]

/-- Exponential state-count bound `|Q| ≤ |A| * 2^(|S| * |A|) + |A| + 1` (`main.tex:567-568`). -/
theorem card_automatonStateFor_le {A S : Type*} [Fintype A] [Fintype S] (F : Set (S × A × A))
    [Fintype (AutomatonStateFor A S F)] :
    Fintype.card (AutomatonStateFor A S F) ≤
      Fintype.card A * 2 ^ (Fintype.card S * Fintype.card A) + Fintype.card A + 1 := by
  classical
  rw [card_automatonStateFor_eq (F := F)]
  have hsum : ∑ a : A, (2 ^ Fintype.card { x : S × A // (x.1, x.2, a) ∉ F } - 1) ≤
      ∑ _a : A, 2 ^ (Fintype.card S * Fintype.card A) := by
    apply Finset.sum_le_sum
    intro a _
    have hle : Fintype.card { x : S × A // (x.1, x.2, a) ∉ F } ≤
        Fintype.card S * Fintype.card A := by
      calc
        Fintype.card { x : S × A // (x.1, x.2, a) ∉ F } ≤ Fintype.card (S × A) :=
          Fintype.card_subtype_le _
        _ = Fintype.card S * Fintype.card A := Fintype.card_prod S A
    calc
      2 ^ Fintype.card { x : S × A // (x.1, x.2, a) ∉ F } - 1
          ≤ 2 ^ Fintype.card { x : S × A // (x.1, x.2, a) ∉ F } := Nat.sub_le _ _
      _ ≤ 2 ^ (Fintype.card S * Fintype.card A) := Nat.pow_le_pow_right (by decide) hle
  rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hsum
  omega

/-- State-count upper bound `|A| * 2^(|S| * |A|) + |A| + 1` for `𝒜_σ` (`main.tex:567-568`). -/
@[expose] def stateCountBound (A S : Type*) [Fintype A] [Fintype S] : ℕ :=
  Fintype.card A * 2 ^ (Fintype.card S * Fintype.card A) + Fintype.card A + 1

theorem card_automatonState_le {A S : Type*} [Semigroup S] [PartialOrder S] [Fintype A] [Fintype S]
    (σ : FreeSemigroup A →ₙ* S) [Fintype (AutomatonState σ)] :
    Fintype.card (AutomatonState σ) ≤ stateCountBound A S :=
  card_automatonStateFor_le (F := badTriples σ)

end StateCount

/-! ### Avoidance, Finite Set of Avoiding Words, and Periodic Words (`cor:periodic-word`) -/

section AvoidanceEquiv

variable {A S : Type*} [Semigroup S]

private theorem extract_eq_take_drop {v : Cslib.ωSequence A} {m len : ℕ} :
    v.extract m (m + len) = (v.drop m).take len := by
  simp [Cslib.ωSequence.extract_eq_drop_take]

private theorem omega_drop_apply (v : Cslib.ωSequence A) (m k : ℕ) :
    (v.drop m) k = v (m + k) := by
  change v (k + m) = v (m + k)
  rw [Nat.add_comm]

private theorem take_split_extract (v : Cslib.ωSequence A) {m len n : ℕ} (h : m + len ≤ n) :
    v.take n = v.take m ++ v.extract m (m + len) ++ (v.drop (m + len)).take (n - (m + len)) := by
  have hlen_ex : (v.extract m (m + len)).length = len := by
    simp [Cslib.ωSequence.extract_eq_drop_take]
  apply List.ext_getElem
  · simp [hlen_ex]; omega
  · intro i hi₁ hi₂
    have hi : i < n := by simpa using hi₁
    have hgetL : (v.take n)[i] = v i := by
      have hq := Cslib.ωSequence.getElem?_take (s := v) hi
      rw [List.getElem?_eq_getElem hi₁, Option.some.injEq] at hq
      exact hq
    rw [hgetL]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [hlen_ex]; omega),
        List.getElem_append_left (by simp; omega)]
      have hq := Cslib.ωSequence.getElem?_take (s := v) him
      rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hq
      exact hq.symm
    · by_cases himl : i < m + len
      · rw [List.getElem_append_left (by simp [hlen_ex]; omega),
          List.getElem_append_right (by simp; omega)]
        simp only [Cslib.ωSequence.length_take]
        have hgetE : (v.extract m (m + len))[i - m]? = some (v (m + (i - m))) := by
          rw [extract_eq_take_drop, Cslib.ωSequence.getElem?_take (s := v.drop m) (k := i - m)
            (by omega), omega_drop_apply]
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hgetE
        rw [hgetE]
        congr 1
        omega
      · rw [List.getElem_append_right (by simp [hlen_ex]; omega)]
        simp only [List.length_append, Cslib.ωSequence.length_take, hlen_ex]
        have hgetR : ((v.drop (m + len)).take (n - (m + len)))[i - (m + len)]? =
            some (v (m + len + (i - (m + len)))) := by
          rw [Cslib.ωSequence.getElem?_take (s := v.drop (m + len)) (k := i - (m + len))
            (by omega), omega_drop_apply]
        rw [List.getElem?_eq_getElem (by simp; omega), Option.some.injEq] at hgetR
        rw [hgetR]
        congr 1
        omega

private theorem take_mul_length_periodicOmega (u : FreeSemigroup A) (m : ℕ) :
    (periodicOmega u).take (m * u.length) = List.flatten (List.replicate m (toList u)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (periodicOmega u).take ((m + 1) * u.length) =
        (periodicOmega u).take (m * u.length) ++
          (periodicOmega u).extract (m * u.length) (m * u.length + u.length) := by
      have h := take_split_extract (periodicOmega u)
        (m := m * u.length) (len := u.length) (n := (m + 1) * u.length)
        (by rw [Nat.add_mul, one_mul])
      have hsub : (m + 1) * u.length - (m * u.length + u.length) = 0 := by
        rw [Nat.add_mul, one_mul]; exact Nat.sub_self _
      rw [hsub] at h
      simpa using h
    rw [hsplit, ih, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    congr 1
    apply List.ext_getElem
    · simp [Cslib.ωSequence.extract_eq_drop_take]
    · intro i hi₁ hi₂
      have hi : i < u.length := by simpa [Cslib.ωSequence.extract_eq_drop_take] using hi₁
      have hget : ((periodicOmega u).extract (m * u.length) (m * u.length + u.length))[i]? =
          some (periodicOmega u (m * u.length + i)) := by
        rw [extract_eq_take_drop, Cslib.ωSequence.getElem?_take (k := i) hi, omega_drop_apply]
      rw [List.getElem?_eq_getElem hi₁, Option.some.injEq] at hget
      rw [hget, Nat.add_comm, periodicOmega_add_mul_length, periodicOmega_apply]
      simp [Nat.mod_eq_of_lt hi]

/-- A word `w ∈ A^+` avoids `langOfForbidden σ F` iff `Fac_σ(w)` is disjoint from `F`. -/
theorem disjoint_facSigma_iff_avoids (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    (w : FreeSemigroup A) :
    Disjoint (facSigma σ w) F ↔
      ∀ u ∈ langOfForbidden σ F, ¬∃ p q : List A, toList w = p ++ u ++ q := by
  rw [Set.disjoint_left]
  constructor
  · rintro hdisj u ⟨v, hv_len, rfl, hvF⟩ ⟨p, q, hpq⟩
    exact hdisj ⟨v, ⟨hv_len, p, q, hpq⟩, rfl⟩ hvF
  · rintro havoid t ⟨v, ⟨hv_len, p, q, hpq⟩, rfl⟩ hvF
    exact havoid (toList v) ⟨v, hv_len, rfl, hvF⟩ ⟨p, q, hpq⟩

/-- An infinite word `v` avoids `langOfForbidden σ F` iff every prefix of `v` has a defined
run from `ι`. -/
theorem avoids_omega_iff_forall_runListFor_isSome (σ : FreeSemigroup A →ₙ* S)
    (F : Set (S × A × A)) (v : Cslib.ωSequence A) :
    (∀ u ∈ langOfForbidden σ F, ¬IsFactorOfOmega u v) ↔
      ∀ n : ℕ, (runListFor σ F .init (v.take n)).isSome := by
  constructor
  · intro havoid n
    cases n with
    | zero => simp [runListFor]
    | succ n =>
      have hne : v.take (n + 1) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp at this
      let w : FreeSemigroup A := ofList (v.take (n + 1)) hne
      change (runFor σ F .init w).isSome
      rw [(runFor_spec σ F w).1, disjoint_facSigma_iff_avoids]
      rintro u hu ⟨p, q, hpq⟩
      apply havoid u hu
      rw [isFactorOfOmega_iff]
      refine ⟨p.length, ?_⟩
      have hlen_w : p.length + u.length ≤ n + 1 := by
        have h := congrArg List.length hpq
        simp only [w, toList_ofList, Cslib.ωSequence.length_take, List.length_append] at h
        omega
      have hsplit := take_split_extract v hlen_w
      have htake_eq : v.take (n + 1) = p ++ u ++ q := by simpa [w] using hpq
      rw [htake_eq] at hsplit
      have hpu : p ++ u = v.take p.length ++ v.extract p.length (p.length + u.length) :=
        List.append_inj_left hsplit (by simp [Cslib.ωSequence.extract_eq_drop_take])
      have hu_eq : u = v.extract p.length (p.length + u.length) :=
        List.append_inj_right hpu (by simp)
      exact hu_eq.symm
  · rintro hrun u hu hfac
    obtain ⟨m, hm⟩ := (isFactorOfOmega_iff u v).mp hfac
    set n := m + u.length
    have hne : v.take n ≠ [] := by
      obtain ⟨w, hw_len, rfl, _⟩ := hu
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [Cslib.ωSequence.length_take, List.length_nil, n, length_toList] at hlen
      omega
    let w : FreeSemigroup A := ofList (v.take n) hne
    have hrun_w : (runFor σ F .init w).isSome := by
      simpa [runFor, w] using hrun n
    rw [(runFor_spec σ F w).1, disjoint_facSigma_iff_avoids] at hrun_w
    apply hrun_w u hu
    refine ⟨v.take m, [], ?_⟩
    have hsplit := take_split_extract v (m := m) (len := u.length) (n := n) le_rfl
    rw [Nat.sub_self, hm] at hsplit
    simpa [w] using hsplit

private theorem finite_freeSemigroup_length_lt [Finite A] (B : ℕ) :
    { w : FreeSemigroup A | w.length < B }.Finite := by
  let g : { w : FreeSemigroup A // w.length < B } → (Fin B → Option A) :=
    fun ⟨w, _⟩ i ↦ (toList w)[i.val]?
  have hginj : Function.Injective g := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ h
    apply Subtype.ext
    apply toList_injective
    apply List.ext_getElem?
    intro i
    by_cases hi : i < B
    · exact congrFun h ⟨i, hi⟩
    · have h1 : (toList w₁).length ≤ i := by rw [length_toList]; omega
      have h2 : (toList w₂).length ≤ i := by rw [length_toList]; omega
      rw [List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  have : Finite { w : FreeSemigroup A // w.length < B } := Finite.of_injective g hginj
  exact Set.toFinite _

/-- Pigeonhole cycle extraction: if some word of length `N ≥ |Q|` has a defined run from `ι`,
then there is a periodic infinite word `u^∞` avoiding `langOfForbidden σ F`. -/
theorem exists_periodic_avoiding_of_runListFor_isSome [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    {N : ℕ} (hN : ∀ inst : Fintype (AutomatonStateFor A S F),
      @Fintype.card _ inst ≤ N)
    {w : List A} (hw_len : w.length = N)
    (hw_run : (runListFor σ F .init w).isSome) :
    ∃ u : FreeSemigroup A, ∀ z ∈ langOfForbidden σ F, ¬IsFactorOfOmega z (periodicOmega u) := by
  classical
  have : Finite (AutomatonStateFor A S F) := finite_automatonStateFor F
  let instQ : Fintype (AutomatonStateFor A S F) := Fintype.ofFinite _
  have hN_card : @Fintype.card _ instQ ≤ N := hN instQ
  have hpref_isSome : ∀ k : Fin (N + 1), (runListFor σ F .init (w.take k.val)).isSome := by
    intro k
    have hsplit : w = w.take k.val ++ w.drop k.val := (List.take_append_drop k.val w).symm
    exact runListFor_isSome_of_append (hsplit ▸ hw_run)
  let f : Fin (N + 1) → AutomatonStateFor A S F :=
    fun k ↦ (runListFor σ F .init (w.take k.val)).get (hpref_isSome k)
  have hlt_card : @Fintype.card _ instQ < Fintype.card (Fin (N + 1)) := by
    rw [Fintype.card_fin]
    omega
  obtain ⟨i, j, hij_ne, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hfij.symm
      (lt_of_le_of_ne (not_lt.mp hij) (fun h ↦ hij_ne (Fin.ext h.symm)))
  let v_pre : List A := w.take i.val
  let u_list : List A := (w.drop i.val).take (j.val - i.val)
  have hu_len : u_list.length = j.val - i.val := by
    simp only [u_list, List.length_take, List.length_drop, hw_len]
    omega
  have hu_ne : u_list ≠ [] := by
    intro hnil
    have h0 := congrArg List.length hnil
    rw [hu_len, List.length_nil] at h0
    omega
  let u : FreeSemigroup A := ofList u_list hu_ne
  have htake_j : w.take j.val = v_pre ++ u_list := by
    have h1 : j.val = i.val + (j.val - i.val) := by omega
    conv_lhs => rw [h1]
    exact List.take_add (l := w) (i := i.val) (j := j.val - i.val)
  have hrun_i : runListFor σ F .init v_pre = some (f i) := (Option.some_get (hpref_isSome i)).symm
  have hrun_j : runListFor σ F .init (v_pre ++ u_list) = some (f j) := by
    rw [← htake_j]
    exact (Option.some_get (hpref_isSome j)).symm
  have hloop : runListFor σ F (f i) u_list = some (f i) := by
    rw [runListFor_append, hrun_i, Option.bind_some, ← hfij] at hrun_j
    exact hrun_j
  have hiter : ∀ m : ℕ,
      runListFor σ F .init (v_pre ++ List.flatten (List.replicate m u_list)) = some (f i) := by
    intro m
    induction m with
    | zero => simpa using hrun_i
    | succ m ih =>
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, ← List.append_assoc,
        runListFor_append, ih, Option.bind_some, hloop]
  refine ⟨u, fun z hz hfac ↦ ?_⟩
  obtain ⟨pos, hpos⟩ := (isFactorOfOmega_iff z (periodicOmega u)).mp hfac
  set m := pos + z.length + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hbound : pos + z.length ≤ m * u.length := by
    have hu1 : 1 ≤ u.length := Nat.succ_le_succ (Nat.zero_le _)
    have : m * 1 ≤ m * u.length := Nat.mul_le_mul_left m hu1
    omega
  have hrep_ne : List.flatten (List.replicate m (toList u)) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [← take_mul_length_periodicOmega u m, Cslib.ωSequence.length_take, List.length_nil] at hlen
    have hu1 : 1 ≤ u.length := Nat.succ_le_succ (Nat.zero_le _)
    have : 1 ≤ m * u.length := Nat.mul_pos hm_pos hu1
    omega
  have hW_ne : v_pre ++ List.flatten (List.replicate m (toList u)) ≠ [] :=
    List.append_ne_nil_of_right_ne_nil v_pre hrep_ne
  let W : FreeSemigroup A := ofList (v_pre ++ List.flatten (List.replicate m (toList u))) hW_ne
  have hrun_W : (runFor σ F .init W).isSome := by
    have h1 : toList W = v_pre ++ List.flatten (List.replicate m u_list) := by
      simp [W, u]
    rw [runFor, h1, hiter m]
    rfl
  rw [(runFor_spec σ F W).1, disjoint_facSigma_iff_avoids] at hrun_W
  apply hrun_W z hz
  have hsplit := take_split_extract (periodicOmega u) (m := pos) (len := z.length)
    (n := m * u.length) hbound
  rw [take_mul_length_periodicOmega u m, hpos] at hsplit
  refine ⟨v_pre ++ (periodicOmega u).take pos,
    ((periodicOmega u).drop (pos + z.length)).take (m * u.length - (pos + z.length)), ?_⟩
  simp only [W, toList_ofList]
  rw [hsplit]
  simp only [List.append_assoc]

/-- Five-way equivalence for any forbidden triple set `F` over finite `A` and `S`:
1. `langOfForbidden σ F` is avoidable (not unavoidable);
2. the automaton has an infinite path from `ι`;
3. there are infinitely many non-letter words with `Fac_σ(w) ∩ F = ∅`;
4. there is a periodic infinite word `u^∞` avoiding `langOfForbidden σ F`;
5. there exists a word of length `N` (for any `N ≥ |Q|`) with a defined run from `ι`. -/
theorem avoidance_equivalences [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A))
    {N : ℕ} (hN : ∀ inst : Fintype (AutomatonStateFor A S F),
      @Fintype.card _ inst ≤ N) :
    (¬IsUnavoidable (langOfForbidden σ F) ↔ HasInfinitePathFor σ F) ∧
    (HasInfinitePathFor σ F ↔
      { w : FreeSemigroup A | 2 ≤ w.length ∧ Disjoint (facSigma σ w) F }.Infinite) ∧
    (HasInfinitePathFor σ F ↔
      ∃ u : FreeSemigroup A, ∀ z ∈ langOfForbidden σ F, ¬IsFactorOfOmega z (periodicOmega u)) ∧
    (HasInfinitePathFor σ F ↔
      ∃ w : List A, w.length = N ∧ (runListFor σ F .init w).isSome) := by
  have h12 : ¬IsUnavoidable (langOfForbidden σ F) ↔ HasInfinitePathFor σ F := by
    rw [isUnavoidable_iff, not_forall, hasInfinitePathFor_iff_exists_omega]
    constructor
    · rintro ⟨v, hv⟩
      push Not at hv
      exact ⟨v, (avoids_omega_iff_forall_runListFor_isSome σ F v).mp hv⟩
    · rintro ⟨v, hv⟩
      refine ⟨v, ?_⟩
      push Not
      exact (avoids_omega_iff_forall_runListFor_isSome σ F v).mpr hv
  have h2_to_inf : HasInfinitePathFor σ F →
      { w : FreeSemigroup A | 2 ≤ w.length ∧ Disjoint (facSigma σ w) F }.Infinite := by
    intro hpath
    rw [hasInfinitePathFor_iff_exists_omega] at hpath
    obtain ⟨v, hv⟩ := hpath
    let g : ℕ → FreeSemigroup A := fun k ↦
      ofList (v.take (k + 2)) (by
        intro hnil
        have := congrArg List.length hnil
        simp at this)
    have hginj : Function.Injective g := by
      intro k₁ k₂ h
      have hlen := congrArg FreeSemigroup.length h
      simp only [g, ← length_toList, toList_ofList, Cslib.ωSequence.length_take] at hlen
      omega
    refine Set.infinite_of_injective_forall_mem hginj (fun k ↦ ⟨?_, ?_⟩)
    · have hlen : (g k).length = k + 2 := by
        rw [← length_toList, toList_ofList, Cslib.ωSequence.length_take]
      omega
    · rw [← (runFor_spec σ F (g k)).1]
      simpa [runFor, g] using hv (k + 2)
  have hinf_to_len : { w : FreeSemigroup A | 2 ≤ w.length ∧ Disjoint (facSigma σ w) F }.Infinite →
      ∃ w : List A, w.length = N ∧ (runListFor σ F .init w).isSome := by
    intro hinf
    have hfin := finite_freeSemigroup_length_lt (A := A) (max N 2)
    obtain ⟨w, ⟨_, hdisj⟩, hw_nlt⟩ := (hinf.sdiff hfin).nonempty
    simp only [Set.mem_ofPred_eq, not_lt] at hw_nlt
    have hrun : (runListFor σ F .init (toList w)).isSome :=
      (runFor_spec σ F w).1.mpr hdisj
    have hle : N ≤ w.length := le_trans (le_max_left N 2) hw_nlt
    refine ⟨(toList w).take N, by simp [hle], ?_⟩
    exact runListFor_isSome_of_append
      (by rwa [List.take_append_drop N (toList w)])
  have hlen_to_per : (∃ w : List A, w.length = N ∧ (runListFor σ F .init w).isSome) →
      ∃ u : FreeSemigroup A, ∀ z ∈ langOfForbidden σ F, ¬IsFactorOfOmega z (periodicOmega u) := by
    rintro ⟨w, hlen, hrun⟩
    exact exists_periodic_avoiding_of_runListFor_isSome σ F hN hlen hrun
  have hper_to_1 : (∃ u : FreeSemigroup A,
      ∀ z ∈ langOfForbidden σ F, ¬IsFactorOfOmega z (periodicOmega u)) →
      ¬IsUnavoidable (langOfForbidden σ F) := by
    rintro ⟨u, hu⟩ hunav
    obtain ⟨z, hz, hfac⟩ := (isUnavoidable_iff _).mp hunav (periodicOmega u)
    exact hu z hz hfac
  exact ⟨h12,
    ⟨h2_to_inf, fun hinf ↦ h12.mp (hper_to_1 (hlen_to_per (hinf_to_len hinf)))⟩,
    ⟨fun h2 ↦ hlen_to_per (hinf_to_len (h2_to_inf h2)), fun hp ↦ h12.mp (hper_to_1 hp)⟩,
    ⟨fun h2 ↦ hinf_to_len (h2_to_inf h2), fun hl ↦ h12.mp (hper_to_1 (hlen_to_per hl))⟩⟩

private lemma twoSidedLang_avoidance_equivalences [PartialOrder S] [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) :
    (¬IsUnavoidable (twoSidedLang σ) ↔ HasInfinitePath σ) ∧
      (HasInfinitePath σ ↔
        { w : FreeSemigroup A | 2 ≤ w.length ∧ Disjoint (facSigma σ w) (badTriples σ) }.Infinite) ∧
      (HasInfinitePath σ ↔
        ∃ u : FreeSemigroup A, ∀ z ∈ twoSidedLang σ, ¬IsFactorOfOmega z (periodicOmega u)) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype S := Fintype.ofFinite S
  have heq := avoidance_equivalences σ (badTriples σ) (N := stateCountBound A S)
    (fun inst ↦ @card_automatonState_le _ _ _ _ _ _ σ inst)
  rw [← langOfForbidden_badTriples σ]
  exact ⟨heq.1, heq.2.1, heq.2.2.1⟩

/-- **Corollary `cor:periodic-word`** (`main.tex:560-565`): There is an infinite word avoiding
`L_σ` if and only if there is a periodic infinite word `u^∞` avoiding `L_σ`. -/
theorem exists_avoiding_twoSidedLang_iff_periodic [PartialOrder S] [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) :
    (¬IsUnavoidable (twoSidedLang σ)) ↔
      ∃ u : FreeSemigroup A, ∀ z ∈ twoSidedLang σ, ¬IsFactorOfOmega z (periodicOmega u) :=
  (twoSidedLang_avoidance_equivalences σ).1.trans (twoSidedLang_avoidance_equivalences σ).2.2

/-- One-sided periodic word reduction (`main.tex:572-573`): there is an infinite word avoiding
`oneSidedLang σ = { a w | a ∈ A, w ∈ A^+, σ(a) ≤ σ(a w) }` iff there is a periodic infinite word
`u^∞` avoiding `oneSidedLang σ`. -/
theorem exists_avoiding_oneSidedLang_iff_periodic [PartialOrder S] [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) :
    (¬IsUnavoidable (oneSidedLang σ)) ↔
      ∃ u : FreeSemigroup A, ∀ z ∈ oneSidedLang σ, ¬IsFactorOfOmega z (periodicOmega u) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have : Fintype S := Fintype.ofFinite S
  have heq := avoidance_equivalences σ (oneSidedBadTriples σ) (N := stateCountBound A S)
    (fun inst ↦ @card_automatonStateFor_le _ _ _ _ (oneSidedBadTriples σ) inst)
  rw [← langOfForbidden_oneSidedBadTriples σ]
  exact heq.1.trans heq.2.2.1

/-- Unavoidability of `L_σ` is equivalent to `𝒜_σ` having no infinite path from `ι`. -/
theorem isUnavoidable_twoSidedLang_iff_not_hasInfinitePath [PartialOrder S] [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) :
    IsUnavoidable (twoSidedLang σ) ↔ ¬HasInfinitePath σ :=
  (not_iff_comm.mp (twoSidedLang_avoidance_equivalences σ).1).symm

/-- Unavoidability of `L_σ` is equivalent to finiteness of `{ w ∈ A^+ \ A | Fac_σ(w) ∩ F = ∅ }`
(used for the unnamed lemma at `main.tex:486-492`). -/
theorem isUnavoidable_twoSidedLang_iff_finite_avoiding [PartialOrder S] [Finite A] [Finite S]
    (σ : FreeSemigroup A →ₙ* S) :
    IsUnavoidable (twoSidedLang σ) ↔
      { w : FreeSemigroup A | 2 ≤ w.length ∧ Disjoint (facSigma σ w) (badTriples σ) }.Finite := by
  have h := (twoSidedLang_avoidance_equivalences σ).1.trans
    (twoSidedLang_avoidance_equivalences σ).2.1
  rw [Set.Infinite] at h
  exact not_iff_not.mp h

end AvoidanceEquiv

/-! ### Computable Finite-Set Automaton Twin and Decision Procedure -/

section ComputableAutomaton

variable {A S : Type*} [Semigroup S]

/-- Computable finite-set representation of states of `𝒜_σ` for decision procedures and
explicit reachability computations. -/
inductive FinAutomatonState (A S : Type*)
  | init
  | letter (a : A)
  | coherent (M : Finset (S × A × A)) (a : A)
  deriving DecidableEq

/-- Computable transition function on `FinAutomatonState A S` parameterized by a boolean
forbidden-triple predicate `pF`. -/
@[expose] def finStepFor [DecidableEq A] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (pF : S × A × A → Bool) :
    FinAutomatonState A S → A → Option (FinAutomatonState A S)
  | .init, a => some (.letter a)
  | .letter b, a =>
    let t := (σ (FreeSemigroup.of b * FreeSemigroup.of a), b, a)
    if pF t then none else some (.coherent {t} a)
  | .coherent M c, a =>
    let M' := M.image (fun t ↦ (t.1 * σ (FreeSemigroup.of a), t.2.1, a)) ∪
      {(σ (FreeSemigroup.of c * FreeSemigroup.of a), c, a)}
    if ∀ t ∈ M', pF t = false then some (.coherent M' a) else none

/-- Computable word run on `FinAutomatonState A S`. -/
@[expose] def finRunListFor [DecidableEq A] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (pF : S × A × A → Bool)
    (q : FinAutomatonState A S) : List A → Option (FinAutomatonState A S)
  | [] => some q
  | a :: w => (finStepFor σ pF q a).bind fun q' ↦ finRunListFor σ pF q' w

/-- Computable finset of states reachable from `init` in exactly `n` steps. -/
@[expose] def reachableInSteps [Fintype A] [DecidableEq A] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (pF : S × A × A → Bool) : ℕ → Finset (FinAutomatonState A S)
  | 0 => {.init}
  | n + 1 =>
    (reachableInSteps σ pF n).biUnion fun q ↦
      (Finset.univ : Finset A).biUnion fun a ↦ (finStepFor σ pF q a).toFinset

/-- Simulation relation between `AutomatonStateFor A S F` and `FinAutomatonState A S`. -/
def FinStateRel {F : Set (S × A × A)} :
    AutomatonStateFor A S F → FinAutomatonState A S → Prop
  | .init, .init => True
  | .letter a, .letter b => a = b
  | .coherent M a _ _ _, .coherent fM b => (fM : Set (S × A × A)) = M ∧ a = b
  | _, _ => False

theorem finStepFor_rel [DecidableEq A] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) (pF : S × A × A → Bool)
    (hpF : ∀ t, pF t = true ↔ t ∈ F)
    {q : AutomatonStateFor A S F} {fq : FinAutomatonState A S}
    (hrel : FinStateRel q fq) (a : A) :
    Option.Rel FinStateRel (stepFor σ F q a) (finStepFor σ pF fq a) := by
  cases q with
  | init =>
    cases fq with
    | init =>
      simp only [stepFor, finStepFor]
      exact Option.Rel.some rfl
    | letter _ => exact False.elim hrel
    | coherent _ _ => exact False.elim hrel
  | letter b =>
    cases fq with
    | init => exact False.elim hrel
    | letter b' =>
      change b = b' at hrel
      subst hrel
      unfold stepFor finStepFor
      dsimp only
      set t := (σ (FreeSemigroup.of b * FreeSemigroup.of a), b, a)
      have hiff : Disjoint ({t} : Set _) F ↔ pF t = false := by
        rw [Set.disjoint_singleton_left, ← hpF, Bool.eq_false_iff]
      by_cases h1 : Disjoint ({t} : Set _) F
      · have hp : pF (σ (FreeSemigroup.of b * FreeSemigroup.of a), b, a) = false := hiff.mp h1
        rw [dite_eq_left_of_eq_true (eq_true h1)]
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact Option.Rel.some ⟨by simp, rfl⟩
      · have hp : pF (σ (FreeSemigroup.of b * FreeSemigroup.of a), b, a) = true :=
          Bool.eq_true_of_not_eq_false (fun h ↦ h1 (hiff.mpr h))
        rw [dite_eq_right_of_eq_false (eq_false h1)]
        simp only [hp, ↓reduceIte]
        exact Option.Rel.none
    | coherent _ _ => exact False.elim hrel
  | coherent M c hne hdisj hcoh =>
    cases fq with
    | init => exact False.elim hrel
    | letter _ => exact False.elim hrel
    | coherent fM c' =>
      obtain ⟨hfM, rfl⟩ := hrel
      unfold stepFor finStepFor
      dsimp only
      set fM' : Finset (S × A × A) :=
        fM.image (fun t ↦ (t.1 * σ (FreeSemigroup.of a), t.2.1, a)) ∪
          {(σ (FreeSemigroup.of c * FreeSemigroup.of a), c, a)}
      have hset : (fM' : Set (S × A × A)) = extendSet σ M c a := by
        ext t
        simp only [fM', Finset.coe_union, Finset.coe_image, Finset.coe_singleton, Set.mem_union,
          Set.mem_image, Finset.mem_coe, Set.mem_singleton_iff, extendSet, Set.mem_ofPred_eq]
        constructor
        · rintro (⟨⟨s, b, c'⟩, hmem, rfl⟩ | rfl)
          · exact Or.inl ⟨s, b, c', (Set.ext_iff.mp hfM (s, b, c')).mp hmem, rfl⟩
          · exact Or.inr rfl
        · rintro (⟨s, b, c', hmem, rfl⟩ | rfl)
          · exact Or.inl ⟨(s, b, c'), (Set.ext_iff.mp hfM (s, b, c')).mpr hmem, rfl⟩
          · exact Or.inr rfl
      have hiff : Disjoint (extendSet σ M c a) F ↔ ∀ t ∈ fM', pF t = false := by
        rw [← hset, Set.disjoint_left]
        constructor
        · intro h t ht
          have hnotF : t ∉ F := h ht
          rw [Bool.eq_false_iff]
          intro htrue
          exact hnotF ((hpF t).mp htrue)
        · intro h t ht htF
          exact Bool.false_ne_true ((h t ht).symm.trans ((hpF t).mpr htF))
      by_cases h1 : Disjoint (extendSet σ M c a) F
      · have h2 : ∀ t ∈ fM', pF t = false := hiff.mp h1
        rw [dite_eq_left_of_eq_true (eq_true h1)]
        simp only [eq_true h2, ↓reduceIte]
        exact Option.Rel.some ⟨hset, rfl⟩
      · have h2 : ¬∀ t ∈ fM', pF t = false := fun h ↦ h1 (hiff.mpr h)
        rw [dite_eq_right_of_eq_false (eq_false h1)]
        simp only [h2, ↓reduceIte]
        exact Option.Rel.none

theorem finRunListFor_rel [DecidableEq A] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) (pF : S × A × A → Bool)
    (hpF : ∀ t, pF t = true ↔ t ∈ F)
    {q : AutomatonStateFor A S F} {fq : FinAutomatonState A S}
    (hrel : FinStateRel q fq) (w : List A) :
    Option.Rel FinStateRel (runListFor σ F q w) (finRunListFor σ pF fq w) := by
  induction w generalizing q fq with
  | nil => exact Option.Rel.some hrel
  | cons a w ih =>
    simp only [runListFor_cons, finRunListFor]
    have hstep := finStepFor_rel σ F pF hpF hrel a
    rcases hs1 : stepFor σ F q a with _ | q' <;>
      rcases hs2 : finStepFor σ pF fq a with _ | fq'
    · exact Option.Rel.none
    · rw [hs1, hs2] at hstep; cases hstep
    · rw [hs1, hs2] at hstep; cases hstep
    · rw [hs1, hs2] at hstep
      cases hstep with
      | some hrel' => exact ih hrel'

theorem finRunListFor_append [DecidableEq A] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (pF : S × A × A → Bool)
    (fq : FinAutomatonState A S) (u v : List A) :
    finRunListFor σ pF fq (u ++ v) =
      (finRunListFor σ pF fq u).bind fun fq' ↦ finRunListFor σ pF fq' v := by
  induction u generalizing fq with
  | nil => simp [finRunListFor]
  | cons a u ih =>
    simp only [List.cons_append, finRunListFor]
    cases h : finStepFor σ pF fq a with
    | none => rfl
    | some fq' => exact ih fq'

theorem mem_reachableInSteps_iff [Fintype A] [DecidableEq A] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (pF : S × A × A → Bool) (n : ℕ)
    (fq : FinAutomatonState A S) :
    fq ∈ reachableInSteps σ pF n ↔
      ∃ w : List A, w.length = n ∧ finRunListFor σ pF .init w = some fq := by
  induction n generalizing fq with
  | zero =>
    simp only [reachableInSteps, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨[], rfl, rfl⟩
    · rintro ⟨w, rfl, h⟩; injection h with h'; exact h'.symm
  | succ n ih =>
    simp only [reachableInSteps, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Option.mem_toFinset]
    constructor
    · rintro ⟨fq₀, hfq₀, a, hstep⟩
      obtain ⟨w, hwlen, hwrun⟩ := (ih fq₀).mp hfq₀
      refine ⟨w ++ [a], by simp [hwlen], ?_⟩
      rw [finRunListFor_append, hwrun, Option.bind_some]
      simp [finRunListFor, Option.mem_def.mp hstep]
    · rintro ⟨w, hwlen, hwrun⟩
      cases w using List.reverseRecOn with
      | nil => simp at hwlen
      | append_singleton u a =>
        simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hwlen
        rw [finRunListFor_append] at hwrun
        cases hu : finRunListFor σ pF .init u with
        | none => simp [hu] at hwrun
        | some fq₀ =>
          rw [hu, Option.bind_some] at hwrun
          simp only [finRunListFor] at hwrun
          cases hs : finStepFor σ pF fq₀ a with
          | none => simp [hs] at hwrun
          | some fq₁ =>
            rw [hs, Option.bind_some] at hwrun
            injection hwrun with hEq
            subst hEq
            exact ⟨fq₀, (ih fq₀).mpr ⟨u, hwlen, hu⟩, a, Option.mem_def.mpr hs⟩

theorem hasInfinitePathFor_iff_reachableInSteps_nonempty
    [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S]
    (σ : FreeSemigroup A →ₙ* S) (F : Set (S × A × A)) (pF : S × A × A → Bool)
    (hpF : ∀ t, pF t = true ↔ t ∈ F) :
    HasInfinitePathFor σ F ↔
      (reachableInSteps σ pF (stateCountBound A S)).Nonempty := by
  have heq := (avoidance_equivalences σ F (N := stateCountBound A S)
    (fun inst ↦ @card_automatonStateFor_le _ _ _ _ F inst)).2.2.2
  rw [heq]
  constructor
  · rintro ⟨w, hlen, hrun⟩
    have hrel := finRunListFor_rel σ F pF hpF (q := .init) (fq := .init) trivial w
    rcases hr : runListFor σ F .init w with _ | q' <;>
      rcases hfr : finRunListFor σ pF .init w with _ | fq'
    · simp [hr] at hrun
    · rw [hr, hfr] at hrel; cases hrel
    · rw [hr, hfr] at hrel; cases hrel
    · exact ⟨fq', (mem_reachableInSteps_iff σ pF _ fq').mpr ⟨w, hlen, hfr⟩⟩
  · rintro ⟨fq, hfq⟩
    obtain ⟨w, hlen, hfrun⟩ := (mem_reachableInSteps_iff σ pF _ fq).mp hfq
    have hrel := finRunListFor_rel σ F pF hpF (q := .init) (fq := .init) trivial w
    rcases hr : runListFor σ F .init w with _ | q'
    · rw [hr, hfrun] at hrel; cases hrel
    · exact ⟨w, hlen, by simp [hr]⟩

/-- Boolean predicate deciding membership in `badTriples σ`. -/
@[expose] def badTriplesBool [PartialOrder S] [DecidableEq A] [DecidableLE S]
    (σ : FreeSemigroup A →ₙ* S) (t : S × A × A) : Bool :=
  decide (t.2.1 = t.2.2 ∧ σ (FreeSemigroup.of t.2.1) ≤ t.1)

theorem badTriplesBool_eq_true [PartialOrder S] [DecidableEq A] [DecidableLE S]
    (σ : FreeSemigroup A →ₙ* S) (t : S × A × A) :
    badTriplesBool σ t = true ↔ t ∈ badTriples σ := by
  simp [badTriplesBool, badTriples]

/-- Computable decision procedure for `HasInfinitePath σ`. -/
@[expose] def decidable_hasInfinitePath [PartialOrder S]
    [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] [DecidableLE S]
    (σ : FreeSemigroup A →ₙ* S) : Decidable (HasInfinitePath σ) :=
  decidable_of_iff (reachableInSteps σ (badTriplesBool σ) (stateCountBound A S)).Nonempty
    (hasInfinitePathFor_iff_reachableInSteps_nonempty σ (badTriples σ) (badTriplesBool σ)
      (badTriplesBool_eq_true σ)).symm

/-- Computable decision procedure for `IsUnavoidable (twoSidedLang σ)`. -/
@[expose] def decidable_isUnavoidable_twoSidedLang [PartialOrder S]
    [Fintype A] [Fintype S] [DecidableEq A] [DecidableEq S] [DecidableLE S]
    (σ : FreeSemigroup A →ₙ* S) : Decidable (IsUnavoidable (twoSidedLang σ)) :=
  have : Decidable (HasInfinitePath σ) := decidable_hasInfinitePath σ
  decidable_of_iff (¬HasInfinitePath σ)
    (isUnavoidable_twoSidedLang_iff_not_hasInfinitePath σ).symm

end ComputableAutomaton

end Papers.arxiv_2203_06535
