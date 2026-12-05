module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "Quasi-deterministic 5' -> 3'
   Watson-Crick Automata", arXiv:2208.14730, https://arxiv.org/abs/2208.14730, DOI:
   https://doi.org/10.4204/EPTCS.367.11. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14730.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Infix
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# Deterministic 1-Limited Normal Form (`2detLIN = D1`) and Theorem 3

This module provides a self-contained proof under standard Lean axioms of the normal-form theorem
of Nagy & Parchami (`Acta Informatica` 58, 2021) cited in Section 4.3 (`main.tex:643-651`) of
Benedek Nagy, *Quasi-deterministic $5' \to 3'$ Watson-Crick Automata* (`arXiv:2208.14730`):
every deterministic sensing $5' \to 3'$ Watson-Crick automaton has an equivalent deterministic
1-limited (`D1`) sensing $5' \to 3'$ Watson-Crick automaton.

## Main results

* `twoDetLIN_eq_d1Lang`: `twoDetLIN T = d1Lang T` (exact language equality).
* `twoDetLIN_subset_qD1Lang`: Section 4.3, Theorem 3 (`2detLIN ⊆ qD1`).
* `SensingWKAutomaton.isDeterministic_iff_singleHead_of_isOneLimited`: Section 4.3 remark
  (`main.tex:653-654`), characterizing `D1` among `qD1` automata as those reading with at most
  one head per state.
-/

public section

namespace Papers.arxiv_2208_14730

universe u v

/-! ### Characterization of `D1` inside `qD1` (Section 4.3 remark, `main.tex:653-654`) -/

/-- A 1-limited sensing WK automaton reads with at most one head in each state if no state has
both a left-reading transition and a right-reading transition. -/
def SensingWKAutomaton.SingleHeadPerState {T : Type u} {Q : Type v}
    (A : SensingWKAutomaton T Q) : Prop :=
  ∀ q : Q,
    (∀ (p : Q) (u v : List T), p ∈ A.step q u v → v = []) ∨
    (∀ (p : Q) (u v : List T), p ∈ A.step q u v → u = [])

/-- **Section 4.3 remark** (`main.tex:653-654`): a 1-limited sensing $5' \to 3'$ WK automaton is
deterministic (`D1`) if and only if it is quasi-deterministic (`qD1`) and in each state at most
one head is allowed to read. -/
theorem SensingWKAutomaton.isDeterministic_iff_singleHead_of_isOneLimited
    {T : Type u} {Q : Type v} (A : SensingWKAutomaton T Q) (h1 : A.IsOneLimited) :
    A.IsDeterministic ↔ A.IsQuasiDeterministic ∧ A.SingleHeadPerState := by
  have h1' := A.isOneLimited_iff.mp h1
  constructor
  · intro hdet
    have hdet' := A.isDeterministic_iff.mp hdet
    refine ⟨A.isQuasiDeterministic_of_isDeterministic hdet, fun q ↦ ?_⟩
    by_cases hL : ∃ (p : Q) (a : T), p ∈ A.step q [a] []
    · left
      rcases hL with ⟨p₁, a, hp₁⟩
      intro p₂ u v hp₂
      rcases h1' q p₂ u v hp₂ with ⟨_, hv⟩ | ⟨rfl, hvlen⟩
      · exact hv
      · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hvlen
        have h := hdet' q p₁ p₂ [a, b] [b] [a] [a] [] [] [b] hp₁ hp₂ rfl rfl
        cases h.1
    · right
      intro p u v hp
      rcases h1' q p u v hp with ⟨hulen, rfl⟩ | ⟨rfl, _⟩
      · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hulen
        exact False.elim (hL ⟨p, a, hp⟩)
      · rfl
  · rintro ⟨hqd, hsh⟩
    rw [A.isDeterministic_iff]
    have hqd' := A.isQuasiDeterministic_iff.mp hqd
    intro q p₁ p₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
    rcases hsh q with hleft | hright
    · have hy₁ : y₁ = [] := hleft p₁ x₁ y₁ hp₁
      have hy₂ : y₂ = [] := hleft p₂ x₂ y₂ hp₂
      subst hy₁ hy₂
      rcases h1' q p₁ x₁ [] hp₁ with ⟨hx₁, _⟩ | ⟨_, hbad⟩
      · rcases h1' q p₂ x₂ [] hp₂ with ⟨hx₂, _⟩ | ⟨_, hbad⟩
        · obtain ⟨a₁, rfl⟩ := List.length_eq_one_iff.mp hx₁
          obtain ⟨a₂, rfl⟩ := List.length_eq_one_iff.mp hx₂
          have hweq : a₁ :: w₁ = a₂ :: w₂ := by
            simpa only [List.append_nil, List.cons_append, List.nil_append] using hw₁.symm.trans hw₂
          have ha : a₁ = a₂ := (List.cons.inj hweq).1
          subst ha
          exact ⟨rfl, rfl, hqd' q p₁ p₂ w w₁ w₂
            (SensingWKAutomaton.Step.mk hp₁ hw₁) (SensingWKAutomaton.Step.mk hp₂ hw₂)⟩
        · cases hbad
      · cases hbad
    · have hx₁ : x₁ = [] := hright p₁ x₁ y₁ hp₁
      have hx₂ : x₂ = [] := hright p₂ x₂ y₂ hp₂
      subst hx₁ hx₂
      rcases h1' q p₁ [] y₁ hp₁ with ⟨hbad, _⟩ | ⟨_, hy₁⟩
      · cases hbad
      · rcases h1' q p₂ [] y₂ hp₂ with ⟨hbad, _⟩ | ⟨_, hy₂⟩
        · cases hbad
        · obtain ⟨b₁, rfl⟩ := List.length_eq_one_iff.mp hy₁
          obtain ⟨b₂, rfl⟩ := List.length_eq_one_iff.mp hy₂
          have hweq : w₁ ++ [b₁] = w₂ ++ [b₂] := by
            simpa only [List.nil_append] using hw₁.symm.trans hw₂
          have hb : b₁ = b₂ := (List.cons.inj (List.append_inj_right' hweq rfl)).1
          subst hb
          exact ⟨rfl, rfl, hqd' q p₁ p₂ w w₁ w₂
            (SensingWKAutomaton.Step.mk hp₁ hw₁) (SensingWKAutomaton.Step.mk hp₂ hw₂)⟩

/-! ### Pairwise-incompatibility parsing tree for `2detLIN = D1` -/

section DetToD1

variable {T : Type u} {Q : Type v}

private lemma exists_snoc_of_ne_nil {v : List T} (hv : v ≠ []) :
    ∃ (v' : List T) (a : T), v = v' ++ [a] := by
  cases hrev : v.reverse with
  | nil =>
    have h0 : v = [] := by
      have h := congrArg List.reverse hrev
      simpa only [List.reverse_reverse, List.reverse_nil] using h
    exact False.elim (hv h0)
  | cons a vr =>
    refine ⟨vr.reverse, a, ?_⟩
    have h := congrArg List.reverse hrev
    simpa only [List.reverse_reverse, List.reverse_cons] using h

private def PairwiseIncompat (S : Finset (List T × List T × Q)) : Prop :=
  ∀ t₁ ∈ S, ∀ t₂ ∈ S,
    (t₁.1 <+: t₂.1 ∨ t₂.1 <+: t₁.1) →
    (t₁.2.1 <:+ t₂.2.1 ∨ t₂.2.1 <:+ t₁.2.1) →
    t₁ = t₂

private lemma exists_all_left_or_right_nonempty {S : Finset (List T × List T × Q)}
    (hinc : PairwiseIncompat S) (hnoEps : ∀ p : Q, ([], [], p) ∉ S) :
    (∀ t ∈ S, t.1 ≠ []) ∨ (∀ t ∈ S, t.2.1 ≠ []) := by
  by_cases hL : ∀ t ∈ S, t.1 ≠ []
  · exact Or.inl hL
  · right
    push Not at hL
    rcases hL with ⟨t₁, ht₁, ht₁L⟩
    intro t₂ ht₂ ht₂R
    have hpref : t₁.1 <+: t₂.1 := ht₁L.symm ▸ List.nil_prefix
    have hsuff : t₂.2.1 <:+ t₁.2.1 := ht₂R.symm ▸ List.nil_suffix
    have heq : t₁ = t₂ := hinc t₁ ht₁ t₂ ht₂ (Or.inl hpref) (Or.inr hsuff)
    subst heq
    rcases t₁ with ⟨u, v, p⟩
    simp only at ht₁L ht₂R
    subst ht₁L ht₂R
    exact hnoEps p ht₁

private lemma eq_of_mem_of_nil_nil_mem {S : Finset (List T × List T × Q)}
    (hinc : PairwiseIncompat S) {p : Q} (hp : ([], [], p) ∈ S)
    {t : List T × List T × Q} (ht : t ∈ S) :
    t = ([], [], p) :=
  hinc t ht ([], [], p) hp (Or.inr List.nil_prefix) (Or.inr List.nil_suffix)

private def derivLeft [DecidableEq T] [DecidableEq Q]
    (S : Finset (List T × List T × Q)) (a : T) : Finset (List T × List T × Q) :=
  S.biUnion fun t ↦ match t.1 with
    | [] => ∅
    | a' :: u' => if a' = a then {(u', t.2.1, t.2.2)} else ∅

private lemma mem_derivLeft_iff [DecidableEq T] [DecidableEq Q]
    {S : Finset (List T × List T × Q)} {a : T} {u' v : List T} {p : Q} :
    (u', v, p) ∈ derivLeft S a ↔ (a :: u', v, p) ∈ S := by
  simp only [derivLeft, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨u, v₁, p₁⟩, ht, hmem⟩
    cases u with
    | nil => cases hmem
    | cons a' u₁ =>
      simp only at hmem
      split_ifs at hmem with ha
      · subst ha
        rcases Finset.mem_singleton.mp hmem with hEq
        cases hEq
        exact ht
      · cases hmem
  · intro hmem
    refine ⟨(a :: u', v, p), hmem, ?_⟩
    simp only [↓reduceIte, Finset.mem_singleton]

private def derivRight [DecidableEq T] [DecidableEq Q]
    (S : Finset (List T × List T × Q)) (a : T) : Finset (List T × List T × Q) :=
  S.biUnion fun t ↦ match t.2.1.reverse with
    | [] => ∅
    | a' :: vr => if a' = a then {(t.1, vr.reverse, t.2.2)} else ∅

private lemma mem_derivRight_iff [DecidableEq T] [DecidableEq Q]
    {S : Finset (List T × List T × Q)} {a : T} {u v' : List T} {p : Q} :
    (u, v', p) ∈ derivRight S a ↔ (u, v' ++ [a], p) ∈ S := by
  simp only [derivRight, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨u₁, v₁, p₁⟩, ht, hmem⟩
    cases hrev : v₁.reverse with
    | nil =>
      rw [hrev] at hmem
      cases hmem
    | cons a' vr =>
      rw [hrev] at hmem
      dsimp only at hmem
      split_ifs at hmem with ha
      · subst ha
        rcases Finset.mem_singleton.mp hmem with hEq
        have hv : v₁ = vr.reverse ++ [a'] := by
          have h1 := congrArg List.reverse hrev
          simpa only [List.reverse_reverse, List.reverse_cons] using h1
        cases hEq
        simpa only [hv] using ht
      · cases hmem
  · intro hmem
    refine ⟨(u, v' ++ [a], p), hmem, ?_⟩
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, ↓reduceIte, List.reverse_reverse, Finset.mem_singleton]

private lemma pairwiseIncompat_derivLeft [DecidableEq T] [DecidableEq Q]
    {S : Finset (List T × List T × Q)} (hinc : PairwiseIncompat S) (a : T) :
    PairwiseIncompat (derivLeft S a) := by
  rintro ⟨u₁, v₁, p₁⟩ h₁ ⟨u₂, v₂, p₂⟩ h₂ hpref hsuff
  rw [mem_derivLeft_iff] at h₁ h₂
  have hpref' : a :: u₁ <+: a :: u₂ ∨ a :: u₂ <+: a :: u₁ := by
    rcases hpref with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, by simpa only [List.cons_append] using congrArg (a :: ·) hr⟩
    · exact Or.inr ⟨r, by simpa only [List.cons_append] using congrArg (a :: ·) hr⟩
  have heq := hinc _ h₁ _ h₂ hpref' hsuff
  cases heq
  rfl

private lemma pairwiseIncompat_derivRight [DecidableEq T] [DecidableEq Q]
    {S : Finset (List T × List T × Q)} (hinc : PairwiseIncompat S) (a : T) :
    PairwiseIncompat (derivRight S a) := by
  rintro ⟨u₁, v₁, p₁⟩ h₁ ⟨u₂, v₂, p₂⟩ h₂ hpref hsuff
  rw [mem_derivRight_iff] at h₁ h₂
  have hsuff' : v₁ ++ [a] <:+ v₂ ++ [a] ∨ v₂ ++ [a] <:+ v₁ ++ [a] := by
    rcases hsuff with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨r, by simpa only [List.append_assoc] using congrArg (· ++ [a]) hr⟩
    · exact Or.inr ⟨r, by simpa only [List.append_assoc] using congrArg (· ++ [a]) hr⟩
  have heq := hinc _ h₁ _ h₂ hpref hsuff'
  rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨hv, rfl⟩
  have hv' : v₁ = v₂ := List.append_cancel_right hv
  subst hv'
  rfl

private def maxComboLen (S : Finset (List T × List T × Q)) : ℕ :=
  S.sup fun t ↦ t.1.length + t.2.1.length

private lemma maxComboLen_derivLeft_lt [DecidableEq T] [DecidableEq Q]
    {S : Finset (List T × List T × Q)} {a : T} (hne : (derivLeft S a).Nonempty) :
    maxComboLen (derivLeft S a) < maxComboLen S := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hsup : ∀ t ∈ derivLeft S a, t.1.length + t.2.1.length + 1 ≤ maxComboLen S := by
    rintro ⟨u', v, p⟩ ht
    rw [mem_derivLeft_iff] at ht
    have hmem : (a :: u').length + v.length ≤ maxComboLen S :=
      Finset.le_sup (f := fun x : List T × List T × Q ↦ x.1.length + x.2.1.length) ht
    simp only [List.length_cons] at hmem
    dsimp only
    omega
  have h1 : maxComboLen (derivLeft S a) ≤ maxComboLen S - 1 := by
    apply Finset.sup_le
    intro t ht
    have h := hsup t ht
    omega
  have hpos : 1 ≤ maxComboLen S := by
    have h := hsup t₀ ht₀
    omega
  omega

private lemma maxComboLen_derivRight_lt [DecidableEq T] [DecidableEq Q]
    {S : Finset (List T × List T × Q)} {a : T} (hne : (derivRight S a).Nonempty) :
    maxComboLen (derivRight S a) < maxComboLen S := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hsup : ∀ t ∈ derivRight S a, t.1.length + t.2.1.length + 1 ≤ maxComboLen S := by
    rintro ⟨u, v', p⟩ ht
    rw [mem_derivRight_iff] at ht
    have hmem : u.length + (v' ++ [a]).length ≤ maxComboLen S :=
      Finset.le_sup (f := fun x : List T × List T × Q ↦ x.1.length + x.2.1.length) ht
    simp only [List.length_append, List.length_singleton] at hmem
    dsimp only
    omega
  have h1 : maxComboLen (derivRight S a) ≤ maxComboLen S - 1 := by
    apply Finset.sup_le
    intro t ht
    have h := hsup t ht
    omega
  have hpos : 1 ≤ maxComboLen S := by
    have h := hsup t₀ ht₀
    omega
  omega

private noncomputable def pool [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) : Finset (List T × List T × Q) :=
  (A.finite_support.toFinset.biUnion fun t ↦
    ((t.2.1.tails.toFinset ×ˢ t.2.2.inits.toFinset) ×ˢ Finset.univ)).image
    fun x ↦ (x.1.1, x.1.2, x.2)

private lemma mem_pool_iff [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) {u v : List T} {p : Q} :
    (u, v, p) ∈ pool A ↔
      ∃ (q : Q) (u₀ v₀ : List T), (A.step q u₀ v₀).Nonempty ∧ u <:+ u₀ ∧ v <+: v₀ := by
  simp only [pool, Finset.mem_image, Finset.mem_biUnion, Finset.mem_product,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_tails,
    List.mem_inits, Finset.mem_univ, and_true, Prod.exists]
  constructor
  · rintro ⟨u₁, v₁, p₁, ⟨q, u₀, v₀, hne, hu, hv⟩, hEq⟩
    cases hEq
    exact ⟨q, u₀, v₀, hne, hu, hv⟩
  · rintro ⟨q, u₀, v₀, hne, hu, hv⟩
    exact ⟨u, v, p, ⟨q, u₀, v₀, hne, hu, hv⟩, rfl⟩

private lemma derivLeft_subset_pool [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) {S : Finset (List T × List T × Q)}
    (hsub : S ⊆ pool A) (a : T) :
    derivLeft S a ⊆ pool A := by
  rintro ⟨u', v, p⟩ hmem
  rw [mem_derivLeft_iff] at hmem
  obtain ⟨q, u₀, v₀, hne, hu, hv⟩ := (mem_pool_iff A).mp (hsub hmem)
  rw [mem_pool_iff]
  refine ⟨q, u₀, v₀, hne, ?_, hv⟩
  rcases hu with ⟨pre, rfl⟩
  exact ⟨pre ++ [a], by simp only [List.append_assoc, List.singleton_append]⟩

private lemma derivRight_subset_pool [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) {S : Finset (List T × List T × Q)}
    (hsub : S ⊆ pool A) (a : T) :
    derivRight S a ⊆ pool A := by
  rintro ⟨u, v', p⟩ hmem
  rw [mem_derivRight_iff] at hmem
  obtain ⟨q, u₀, v₀, hne, hu, hv⟩ := (mem_pool_iff A).mp (hsub hmem)
  rw [mem_pool_iff]
  refine ⟨q, u₀, v₀, hne, hu, ?_⟩
  rcases hv with ⟨suf, rfl⟩
  exact ⟨[a] ++ suf, by simp only [List.append_assoc]⟩

private noncomputable def transOf [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (q : Q) : Finset (List T × List T × Q) := by
  classical
  exact ((A.finite_support.toFinset.filter fun t ↦ t.1 = q).biUnion fun t ↦
    (Finset.univ.filter fun p : Q ↦ p ∈ A.step q t.2.1 t.2.2).image fun p ↦ (t.2.1, t.2.2, p))

private lemma mem_transOf_iff [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (q : Q) {u v : List T} {p : Q} :
    (u, v, p) ∈ transOf A q ↔ p ∈ A.step q u v := by
  classical
  simp only [transOf, Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨q₁, u₁, v₁, ⟨_, rfl⟩, p₁, hp₁, hEq⟩
    cases hEq
    exact hp₁
  · intro hp
    exact ⟨q, u, v, ⟨⟨p, hp⟩, rfl⟩, p, hp, rfl⟩

private lemma transOf_subset_pool [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (q : Q) :
    transOf A q ⊆ pool A := by
  rintro ⟨u, v, p⟩ hmem
  rw [mem_transOf_iff] at hmem
  exact (mem_pool_iff A).mpr ⟨q, u, v, ⟨p, hmem⟩, List.suffix_refl u, List.prefix_refl v⟩

private lemma pairwiseIncompat_transOf [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic) (q : Q) :
    PairwiseIncompat (transOf A q) := by
  have hdet' := A.isDeterministic_iff.mp hdet
  rintro ⟨u₁, v₁, p₁⟩ h₁ ⟨u₂, v₂, p₂⟩ h₂ hpref hsuff
  rw [mem_transOf_iff] at h₁ h₂
  dsimp only at hpref hsuff
  rcases hpref with ⟨x, hx⟩ | ⟨x, hx⟩
  · rcases hsuff with ⟨y, hy⟩ | ⟨y, hy⟩
    · have h := hdet' q p₁ p₂ (u₂ ++ v₂) (x ++ y) [] u₁ v₁ u₂ v₂ h₁ h₂
        (by rw [← hx, ← hy]; simp only [List.append_assoc])
        (by simp only [List.append_nil])
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    · have h := hdet' q p₁ p₂ (u₂ ++ v₁) x y u₁ v₁ u₂ v₂ h₁ h₂
        (by rw [← hx])
        (by rw [← hy]; simp only [List.append_assoc])
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
  · rcases hsuff with ⟨y, hy⟩ | ⟨y, hy⟩
    · have h := hdet' q p₁ p₂ (u₁ ++ v₂) y x u₁ v₁ u₂ v₂ h₁ h₂
        (by rw [← hy]; simp only [List.append_assoc])
        (by rw [← hx])
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    · have h := hdet' q p₁ p₂ (u₁ ++ v₁) [] (x ++ y) u₁ v₁ u₂ v₂ h₁ h₂
        (by simp only [List.append_nil])
        (by rw [← hx, ← hy]; simp only [List.append_assoc])
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl

/-! #### Deterministic `(λ, λ)`-chain resolution -/

private noncomputable def epsNext (A : SensingWKAutomaton T Q) (q : Q) : Option Q := by
  classical
  exact if h : ∃ p : Q, p ∈ A.step q [] [] then some h.choose else none

private lemma epsNext_eq_some_iff (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic)
    {q p : Q} :
    epsNext A q = some p ↔ p ∈ A.step q [] [] := by
  classical
  have hdet' := A.isDeterministic_iff.mp hdet
  unfold epsNext
  split_ifs with h
  · constructor
    · intro heq
      have hp : h.choose = p := Option.some.inj heq
      exact hp ▸ h.choose_spec
    · intro hp
      have heq := (hdet' q h.choose p [] [] [] [] [] [] [] h.choose_spec hp rfl rfl).2.2
      exact congrArg some heq
  · constructor
    · intro heq; cases heq
    · intro hp; exact False.elim (h ⟨p, hp⟩)

private lemma epsNext_eq_none_iff (A : SensingWKAutomaton T Q) {q : Q} :
    epsNext A q = none ↔ ∀ p : Q, p ∉ A.step q [] [] := by
  classical
  unfold epsNext
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · intro hall; exact False.elim (hall h.choose h.choose_spec)
  · constructor
    · intro _ p hp; exact h ⟨p, hp⟩
    · intro _; rfl

private lemma step_eq_of_epsNext_eq_some (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic)
    {q p r : Q} {u v : List T} (heps : epsNext A q = some p) (hr : r ∈ A.step q u v) :
    u = [] ∧ v = [] ∧ r = p := by
  have hp : p ∈ A.step q [] [] := (epsNext_eq_some_iff A hdet).mp heps
  exact A.isDeterministic_iff.mp hdet q r p (u ++ v) [] (u ++ v) u v [] [] hr hp
    (by simp only [List.append_nil]) (by simp only [List.nil_append, List.append_nil])

private noncomputable def epsIter (A : SensingWKAutomaton T Q) : ℕ → Q → Option Q
  | 0, q => some q
  | n + 1, q => (epsIter A n q).bind (epsNext A)

private lemma epsIter_succ_left (A : SensingWKAutomaton T Q) (n : ℕ) (q : Q) :
    epsIter A (n + 1) q = (epsNext A q).bind (epsIter A n) := by
  induction n with
  | zero =>
    simp only [epsIter, Option.bind_some]
    cases epsNext A q <;> rfl
  | succ k ih =>
    change (epsIter A (k + 1) q).bind (epsNext A) = (epsNext A q).bind (epsIter A (k + 1))
    rw [ih]
    cases epsNext A q <;> rfl

private lemma epsIter_add (A : SensingWKAutomaton T Q) (m n : ℕ) (q : Q) :
    epsIter A (m + n) q = (epsIter A m q).bind (epsIter A n) := by
  induction m generalizing q with
  | zero => simp only [Nat.zero_add, epsIter, Option.bind_some]
  | succ k ih =>
    rw [Nat.succ_add, epsIter_succ_left, epsIter_succ_left]
    cases epsNext A q with
    | none => rfl
    | some p => exact ih p

private lemma reaches_of_epsIter_eq_some (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic)
    {n : ℕ} {q q' : Q} (h : epsIter A n q = some q') (w : List T) :
    A.Reaches (q, w) (q', w) := by
  induction n generalizing q with
  | zero =>
    have hq : q = q' := Option.some.inj h
    subst hq
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    rw [epsIter_succ_left] at h
    cases heps : epsNext A q with
    | none => rw [heps] at h; cases h
    | some p =>
      rw [heps, Option.bind_some] at h
      have hp : p ∈ A.step q [] [] := (epsNext_eq_some_iff A hdet).mp heps
      exact Relation.ReflTransGen.head
        (SensingWKAutomaton.Step.mk hp (by simp only [List.nil_append, List.append_nil])) (ih h)

private lemma reaches_of_epsIter_eq_some_rev (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic)
    {n : ℕ} {q q' qF : Q} {w : List T} (hw : w ≠ [])
    (h : epsIter A n q = some q') (hr : A.Reaches (q, w) (qF, [])) :
    A.Reaches (q', w) (qF, []) := by
  induction n generalizing q with
  | zero =>
    have hq : q = q' := Option.some.inj h
    subst hq
    exact hr
  | succ k ih =>
    rw [epsIter_succ_left] at h
    cases heps : epsNext A q with
    | none => rw [heps] at h; cases h
    | some p =>
      rw [heps, Option.bind_some] at h
      rcases Relation.ReflTransGen.cases_head hr with hEq | ⟨c, hstep, hrest⟩
      · exact False.elim (hw (Prod.mk.inj hEq).2)
      · rcases (A.step_iff _ _).mp hstep with ⟨x, y, hst, hw'⟩
        obtain ⟨rfl, rfl, hc1⟩ := step_eq_of_epsNext_eq_some A hdet heps hst
        simp only [List.nil_append, List.append_nil] at hw'
        rcases c with ⟨r, wr⟩
        simp only at hc1 hw'
        subst hc1 hw'
        exact ih h hrest

private lemma epsIter_isSome_all_of_card_isSome [Fintype Q] (A : SensingWKAutomaton T Q) {q : Q}
    (hcard : ∀ i ≤ Fintype.card Q, (epsIter A i q).isSome) :
    ∀ n : ℕ, (epsIter A n q).isSome := by
  let f : Fin (Fintype.card Q + 1) → Q :=
    fun i ↦ (epsIter A i.1 q).get (hcard i.1 (Nat.le_of_lt_succ i.2))
  obtain ⟨i, j, hij, hfij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt f (by simp only [Fintype.card_fin]; omega)
  have hlt : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij)
  have hcycle : ∃ (a d : ℕ), a + d ≤ Fintype.card Q ∧ 0 < d ∧
      epsIter A (a + d) q = epsIter A a q := by
    rcases hlt with h1 | h2
    · refine ⟨i.1, j.1 - i.1, by omega, Nat.sub_pos_of_lt h1, ?_⟩
      rw [Nat.add_sub_of_le (Nat.le_of_lt h1)]
      have hsi := Option.some_get (hcard i.1 (Nat.le_of_lt_succ i.2))
      have hsj := Option.some_get (hcard j.1 (Nat.le_of_lt_succ j.2))
      rw [← hsj, ← hsi]
      exact congrArg some hfij.symm
    · refine ⟨j.1, i.1 - j.1, by omega, Nat.sub_pos_of_lt h2, ?_⟩
      rw [Nat.add_sub_of_le (Nat.le_of_lt h2)]
      have hsi := Option.some_get (hcard i.1 (Nat.le_of_lt_succ i.2))
      have hsj := Option.some_get (hcard j.1 (Nat.le_of_lt_succ j.2))
      rw [← hsi, ← hsj]
      exact congrArg some hfij
  rcases hcycle with ⟨a, d, had, hd, heq⟩
  have hper : ∀ m : ℕ, epsIter A (a + d + m) q = epsIter A (a + m) q := by
    intro m
    rw [epsIter_add, heq, ← epsIter_add]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hle : n ≤ Fintype.card Q
    · exact hcard n hle
    · have hge : a + d ≤ n := by omega
      have hsub : n = a + d + (n - (a + d)) := (Nat.add_sub_of_le hge).symm
      rw [hsub, hper]
      exact ih (a + (n - (a + d))) (by omega)

private lemma exists_epsNext_none_of_not_all_isSome [Fintype Q] (A : SensingWKAutomaton T Q) {q : Q}
    (hnot : ¬ ∀ n : ℕ, (epsIter A n q).isSome) :
    ∃ n ≤ Fintype.card Q, ∃ q' : Q, epsIter A n q = some q' ∧ epsNext A q' = none := by
  have hnotcard : ¬ ∀ i ≤ Fintype.card Q, (epsIter A i q).isSome :=
    fun h ↦ hnot (epsIter_isSome_all_of_card_isSome A h)
  push Not at hnotcard
  have hex : ∃ i : ℕ, ¬ (epsIter A i q).isSome := by
    rcases hnotcard with ⟨i, _, hi⟩
    exact ⟨i, by simp only [hi, Bool.false_eq_true, not_false_eq_true]⟩
  classical
  let m := Nat.find hex
  have hm_bad : ¬ (epsIter A m q).isSome := Nat.find_spec hex
  have hm_le : m ≤ Fintype.card Q := by
    rcases hnotcard with ⟨i, hi_le, hi_none⟩
    exact le_trans (Nat.find_min' hex
      (by simp only [hi_none, Bool.false_eq_true, not_false_eq_true])) hi_le
  cases hm : m with
  | zero =>
    rw [hm] at hm_bad
    exact False.elim (hm_bad rfl)
  | succ k =>
    have hk_some : (epsIter A k q).isSome := by
      by_contra hcon
      have hklt : k < Nat.find hex := by
        change k < m
        omega
      exact Nat.find_min hex hklt hcon
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.mp hk_some
    refine ⟨k, by omega, q', hq', ?_⟩
    have hnone : epsIter A (k + 1) q = none := by
      cases hval : epsIter A (k + 1) q with
      | none => rfl
      | some _ =>
        exfalso
        rw [hm, hval] at hm_bad
        exact hm_bad rfl
    rw [epsIter, hq', Option.bind_some] at hnone
    exact hnone

private noncomputable def resolve [Fintype Q] (A : SensingWKAutomaton T Q) (q : Q) : Option Q := by
  classical
  exact if h : ∃ n ≤ Fintype.card Q, ∃ q' : Q, epsIter A n q = some q' ∧ epsNext A q' = none
    then some h.choose_spec.2.choose
    else none

private lemma resolve_eq_some_spec [Fintype Q] (A : SensingWKAutomaton T Q) {q q' : Q}
    (h : resolve A q = some q') :
    ∃ n ≤ Fintype.card Q, epsIter A n q = some q' ∧ epsNext A q' = none := by
  classical
  unfold resolve at h
  split_ifs at h with hex
  · have hq : hex.choose_spec.2.choose = q' := Option.some.inj h
    subst hq
    exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.choose_spec⟩

private lemma not_reaches_of_resolve_eq_none [Fintype Q] (A : SensingWKAutomaton T Q)
    (hdet : A.IsDeterministic) {q qF : Q} {w : List T} (hw : w ≠ [])
    (hres : resolve A q = none) :
    ¬ A.Reaches (q, w) (qF, []) := by
  have hall : ∀ n : ℕ, (epsIter A n q).isSome := by
    by_contra hnot
    have hex := exists_epsNext_none_of_not_all_isSome A hnot
    classical
    unfold resolve at hres
    split_ifs at hres
  have hinv : ∀ c₁ c₂ : Q × List T, A.Reaches c₁ c₂ →
      (∀ n : ℕ, (epsIter A n c₁.1).isSome) → c₂.2 = c₁.2 := by
    intro c₁ c₂ hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; rfl
    | @head a b hab _ ih =>
      intro haAll
      have h1 : (epsIter A 1 a.1).isSome := haAll 1
      rw [epsIter_succ_left] at h1
      have hne : (epsNext A a.1).isSome := by
        cases he : epsNext A a.1 with
        | none => rw [he] at h1; cases h1
        | some _ => rfl
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hne
      rcases (A.step_iff _ _).mp hab with ⟨x, y, hstep, haw⟩
      obtain ⟨rfl, rfl, hbp⟩ := step_eq_of_epsNext_eq_some A hdet hp hstep
      simp only [List.nil_append, List.append_nil] at haw
      have hbAll : ∀ n : ℕ, (epsIter A n b.1).isSome := by
        intro n
        have hn := haAll (n + 1)
        rw [epsIter_succ_left, hp, Option.bind_some] at hn
        exact hbp ▸ hn
      exact (ih hbAll).trans haw.symm
  intro hreach
  exact hw (hinv (q, w) (qF, []) hreach hall).symm

private def effAccept (A : SensingWKAutomaton T Q) (q : Q) : Prop :=
  ∃ qF ∈ A.accept, A.Reaches (q, []) (qF, [])

/-! #### State type and transition function of the equivalent `D1` automaton -/

private abbrev MidState [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) :=
  {S : Finset (List T × List T × Q) //
    S ⊆ pool A ∧ PairwiseIncompat S ∧ S.Nonempty ∧ ∀ p : Q, ([], [], p) ∉ S}

private noncomputable instance instFintypeMidState [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) : Fintype (MidState A) := by
  classical
  have hfin : Finite (MidState A) :=
    Finite.of_injective
      (f := fun m : MidState A ↦ (⟨m.1, Finset.mem_powerset.mpr m.2.1⟩ : (pool A).powerset))
      (fun a b h ↦ Subtype.ext (congrArg (fun x : (pool A).powerset ↦ x.1) h))
  exact Fintype.ofFinite (MidState A)

private noncomputable def targetOfDeriv [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (S' : Finset (List T × List T × Q))
    (hsub : S' ⊆ pool A) (hinc : PairwiseIncompat S') : Set (Q ⊕ MidState A) := by
  classical
  exact if hne : S'.Nonempty then
    if heps : ∃ p : Q, ([], [], p) ∈ S' then
      {Sum.inl heps.choose}
    else
      {Sum.inr ⟨S', hsub, hinc, hne, fun p hp ↦ heps ⟨p, hp⟩⟩}
  else ∅

private lemma targetOfDeriv_subsingleton [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (S' : Finset (List T × List T × Q))
    (hsub : S' ⊆ pool A) (hinc : PairwiseIncompat S') :
    (targetOfDeriv A S' hsub hinc).Subsingleton := by
  classical
  unfold targetOfDeriv
  split_ifs
  · exact Set.subsingleton_singleton
  · exact Set.subsingleton_singleton
  · exact Set.subsingleton_empty

private noncomputable def stepOfSet [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (S : Finset (List T × List T × Q))
    (hsub : S ⊆ pool A) (hinc : PairwiseIncompat S)
    (u v : List T) : Set (Q ⊕ MidState A) := by
  classical
  exact if ∀ t ∈ S, t.1 ≠ [] then
    match u, v with
    | [a], [] => targetOfDeriv A (derivLeft S a)
        (derivLeft_subset_pool A hsub a) (pairwiseIncompat_derivLeft hinc a)
    | _, _ => ∅
  else
    match u, v with
    | [], [a] => targetOfDeriv A (derivRight S a)
        (derivRight_subset_pool A hsub a) (pairwiseIncompat_derivRight hinc a)
    | _, _ => ∅

private lemma stepOfSet_finite_support [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (S : Finset (List T × List T × Q))
    (hsub : S ⊆ pool A) (hinc : PairwiseIncompat S) :
    {uv : List T × List T | (stepOfSet A S hsub hinc uv.1 uv.2).Nonempty}.Finite := by
  classical
  unfold stepOfSet
  split_ifs with hL
  · let leftChars : Finset (List T × List T) :=
      S.biUnion fun t ↦ match t.1 with
        | [] => ∅
        | a :: _ => {([a], [])}
    refine leftChars.finite_toSet.subset ?_
    rintro ⟨u, v⟩ hne
    cases u with
    | nil => exact False.elim (Set.not_nonempty_empty hne)
    | cons a u' =>
      cases u' with
      | cons _ _ => exact False.elim (Set.not_nonempty_empty hne)
      | nil =>
        cases v with
        | cons _ _ => exact False.elim (Set.not_nonempty_empty hne)
        | nil =>
          have hdne : (derivLeft S a).Nonempty := by
            by_contra hemp
            change (targetOfDeriv A (derivLeft S a) _ _).Nonempty at hne
            unfold targetOfDeriv at hne
            split_ifs at hne
            exact Set.not_nonempty_empty hne
          obtain ⟨⟨u₁, v₁, p₁⟩, ht⟩ := hdne
          rw [mem_derivLeft_iff] at ht
          simp only [Finset.mem_coe, leftChars, Finset.mem_biUnion]
          exact ⟨(a :: u₁, v₁, p₁), ht, Finset.mem_singleton_self _⟩
  · let rightChars : Finset (List T × List T) :=
      S.biUnion fun t ↦ match t.2.1.reverse with
        | [] => ∅
        | a :: _ => {([], [a])}
    refine rightChars.finite_toSet.subset ?_
    rintro ⟨u, v⟩ hne
    cases u with
    | cons _ _ => exact False.elim (Set.not_nonempty_empty hne)
    | nil =>
      cases v with
      | nil => exact False.elim (Set.not_nonempty_empty hne)
      | cons a v' =>
        cases v' with
        | cons _ _ => exact False.elim (Set.not_nonempty_empty hne)
        | nil =>
          have hdne : (derivRight S a).Nonempty := by
            by_contra hemp
            change (targetOfDeriv A (derivRight S a) _ _).Nonempty at hne
            unfold targetOfDeriv at hne
            split_ifs at hne
            exact Set.not_nonempty_empty hne
          obtain ⟨⟨u₁, v₁, p₁⟩, ht⟩ := hdne
          rw [mem_derivRight_iff] at ht
          simp only [Finset.mem_coe, rightChars, Finset.mem_biUnion]
          refine ⟨(u₁, v₁ ++ [a], p₁), ht, ?_⟩
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
            List.nil_append, List.cons_append, Finset.mem_singleton]

private noncomputable def detToOneLimitedStep [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic)
    (s : Q ⊕ MidState A) (u v : List T) : Set (Q ⊕ MidState A) :=
  match s with
  | Sum.inl q => match resolve A q with
    | none => ∅
    | some q' => stepOfSet A (transOf A q') (transOf_subset_pool A q')
        (pairwiseIncompat_transOf A hdet q') u v
  | Sum.inr m => stepOfSet A m.1 m.2.1 m.2.2.1 u v

private noncomputable def detToOneLimited [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic) :
    SensingWKAutomaton T (Q ⊕ MidState A) where
  start := Sum.inl A.start
  accept := {s | ∃ q : Q, s = Sum.inl q ∧ effAccept A q}
  step := detToOneLimitedStep A hdet
  finite_support := by
    have hper : ∀ s : Q ⊕ MidState A,
        {uv : List T × List T | (detToOneLimitedStep A hdet s uv.1 uv.2).Nonempty}.Finite := by
      intro s
      cases s with
      | inl q =>
        dsimp only [detToOneLimitedStep]
        cases resolve A q with
        | none =>
          have hemp : {uv : List T × List T | (∅ : Set (Q ⊕ MidState A)).Nonempty} = ∅ := by
            ext uv
            simp only [Set.mem_ofPred_eq, Set.not_nonempty_empty, Set.mem_empty_iff_false]
          simpa only [hemp] using Set.finite_empty
        | some q' => exact stepOfSet_finite_support A (transOf A q') _ _
      | inr m => exact stepOfSet_finite_support A m.1 m.2.1 m.2.2.1
    have hunion : (⋃ s : Q ⊕ MidState A,
        (fun uv : List T × List T ↦ (s, uv.1, uv.2)) ''
          {uv : List T × List T | (detToOneLimitedStep A hdet s uv.1 uv.2).Nonempty}).Finite :=
      Set.finite_iUnion fun s ↦ (hper s).image _
    refine hunion.subset ?_
    rintro ⟨s, u, v⟩ hne
    exact Set.mem_iUnion.mpr ⟨s, ⟨(u, v), hne, rfl⟩⟩

private lemma detToOneLimited_isOneLimited [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic) :
    (detToOneLimited A hdet).IsOneLimited := by
  have haux : ∀ (S : Finset (List T × List T × Q)) (hsub : S ⊆ pool A)
      (hinc : PairwiseIncompat S) (p : Q ⊕ MidState A) (u v : List T),
      p ∈ stepOfSet A S hsub hinc u v →
      (u.length = 1 ∧ v = []) ∨ (u = [] ∧ v.length = 1) := by
    intro S hsub hinc p u v hp
    classical
    unfold stepOfSet at hp
    split_ifs at hp with hL
    · cases u with
      | nil => exact False.elim hp
      | cons a u' =>
        cases u' with
        | cons _ _ => exact False.elim hp
        | nil =>
          cases v with
          | cons _ _ => exact False.elim hp
          | nil => exact Or.inl ⟨rfl, rfl⟩
    · cases u with
      | cons _ _ => exact False.elim hp
      | nil =>
        cases v with
        | nil => exact False.elim hp
        | cons a v' =>
          cases v' with
          | cons _ _ => exact False.elim hp
          | nil => exact Or.inr ⟨rfl, rfl⟩
  rw [SensingWKAutomaton.isOneLimited_iff]
  intro s p u v hp
  cases s with
  | inl q =>
    dsimp only [detToOneLimited, detToOneLimitedStep] at hp
    cases hres : resolve A q with
    | none => rw [hres] at hp; exact False.elim hp
    | some q' =>
      rw [hres] at hp
      exact haux _ _ _ p u v hp
  | inr m => exact haux m.1 m.2.1 m.2.2.1 p u v hp

private lemma detToOneLimited_isDeterministic [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic) :
    (detToOneLimited A hdet).IsDeterministic := by
  have haux : ∀ (S : Finset (List T × List T × Q)) (hsub : S ⊆ pool A)
      (hinc : PairwiseIncompat S) (p₁ p₂ : Q ⊕ MidState A) (w w₁ w₂ x₁ y₁ x₂ y₂ : List T),
      p₁ ∈ stepOfSet A S hsub hinc x₁ y₁ → p₂ ∈ stepOfSet A S hsub hinc x₂ y₂ →
      w = x₁ ++ w₁ ++ y₁ → w = x₂ ++ w₂ ++ y₂ →
      x₁ = x₂ ∧ y₁ = y₂ ∧ p₁ = p₂ := by
    intro S hsub hinc p₁ p₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
    classical
    unfold stepOfSet at hp₁ hp₂
    split_ifs at hp₁ hp₂ with hL
    · cases x₁ with
      | nil => exact False.elim hp₁
      | cons a₁ x₁' =>
        cases x₁' with
        | cons _ _ => exact False.elim hp₁
        | nil =>
          cases y₁ with
          | cons _ _ => exact False.elim hp₁
          | nil =>
            cases x₂ with
            | nil => exact False.elim hp₂
            | cons a₂ x₂' =>
              cases x₂' with
              | cons _ _ => exact False.elim hp₂
              | nil =>
                cases y₂ with
                | cons _ _ => exact False.elim hp₂
                | nil =>
                  have ha : a₁ = a₂ := by
                    have h := hw₁.symm.trans hw₂
                    simp only [List.append_nil, List.cons_append, List.nil_append,
                      List.cons.injEq] at h
                    exact h.1
                  subst ha
                  exact ⟨rfl, rfl, targetOfDeriv_subsingleton A _ _ _ hp₁ hp₂⟩
    · cases x₁ with
      | cons _ _ => exact False.elim hp₁
      | nil =>
        cases y₁ with
        | nil => exact False.elim hp₁
        | cons b₁ y₁' =>
          cases y₁' with
          | cons _ _ => exact False.elim hp₁
          | nil =>
            cases x₂ with
            | cons _ _ => exact False.elim hp₂
            | nil =>
              cases y₂ with
              | nil => exact False.elim hp₂
              | cons b₂ y₂' =>
                cases y₂' with
                | cons _ _ => exact False.elim hp₂
                | nil =>
                  have hb : b₁ = b₂ := by
                    have h := hw₁.symm.trans hw₂
                    simp only [List.nil_append] at h
                    exact (List.cons.inj (List.append_inj_right' h rfl)).1
                  subst hb
                  exact ⟨rfl, rfl, targetOfDeriv_subsingleton A _ _ _ hp₁ hp₂⟩
  rw [SensingWKAutomaton.isDeterministic_iff]
  intro s p₁ p₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
  cases s with
  | inl q =>
    dsimp only [detToOneLimited, detToOneLimitedStep] at hp₁ hp₂
    cases hres : resolve A q with
    | none => rw [hres] at hp₁; exact False.elim hp₁
    | some q' =>
      rw [hres] at hp₁ hp₂
      exact haux _ _ _ p₁ p₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂
  | inr m => exact haux m.1 m.2.1 m.2.2.1 p₁ p₂ w w₁ w₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hw₁ hw₂

private lemma stepOfSet_sim [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic) :
    ∀ (k : ℕ) (S : Finset (List T × List T × Q)) (hsub : S ⊆ pool A)
      (hinc : PairwiseIncompat S), (∀ p : Q, ([], [], p) ∉ S) →
      maxComboLen S ≤ k →
      ∀ (w : List T) (qF : Q),
        (∃ (x y : List T) (t : Q ⊕ MidState A) (w₁ : List T),
          t ∈ stepOfSet A S hsub hinc x y ∧ w = x ++ w₁ ++ y ∧
          (detToOneLimited A hdet).Reaches (t, w₁) (Sum.inl qF, [])) ↔
        (∃ (u v : List T) (p : Q) (w' : List T),
          (u, v, p) ∈ S ∧ w = u ++ w' ++ v ∧
          (detToOneLimited A hdet).Reaches (Sum.inl p, w') (Sum.inl qF, [])) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hsub hinc hnoEps hle w qF
    have hSemp : S = ∅ := by
      ext ⟨u, v, p⟩
      simp only [Finset.notMem_empty, iff_false]
      intro hmem
      have hlen : u.length + v.length ≤ maxComboLen S :=
        Finset.le_sup (f := fun x : List T × List T × Q ↦ x.1.length + x.2.1.length) hmem
      have hz : u.length + v.length = 0 := Nat.eq_zero_of_le_zero (le_trans hlen hle)
      have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hu hv
      exact hnoEps p hmem
    subst hSemp
    constructor
    · rintro ⟨x, y, t, w₁, hst, _, _⟩
      unfold stepOfSet at hst
      split_ifs at hst with hL0
      · cases x with
        | nil => exact False.elim hst
        | cons a x' =>
          cases x' with
          | cons _ _ => exact False.elim hst
          | nil =>
            cases y with
            | cons _ _ => exact False.elim hst
            | nil =>
              have hd : derivLeft (∅ : Finset (List T × List T × Q)) a = ∅ := rfl
              dsimp only at hst
              unfold targetOfDeriv at hst
              split_ifs at hst with h1
              · rw [hd] at h1; exact False.elim (Finset.not_nonempty_empty h1)
              · rw [hd] at h1; exact False.elim (Finset.not_nonempty_empty h1)
              · exact False.elim hst
      · exact False.elim (hL0 (fun _ h ↦ False.elim (Finset.notMem_empty _ h)))
    · rintro ⟨_, _, _, _, hmem, _, _⟩
      exact False.elim (Finset.notMem_empty _ hmem)
  | succ k ih =>
    intro S hsub hinc hnoEps hle w qF
    have hdich := exists_all_left_or_right_nonempty hinc hnoEps
    by_cases hL : ∀ t ∈ S, t.1 ≠ []
    · -- Left-reading mode
      cases w with
      | nil =>
        constructor
        · rintro ⟨x, y, t, w₁, hst, hw, _⟩
          unfold stepOfSet at hst
          split_ifs at hst
          cases x with
          | nil => exact False.elim hst
          | cons a x' =>
            simp only [List.cons_append] at hw
            cases hw
        · rintro ⟨u, v, p, w', hmem, hw, _⟩
          have hne : u ≠ [] := hL (u, v, p) hmem
          cases u with
          | nil => exact False.elim (hne rfl)
          | cons _ _ =>
            simp only [List.cons_append] at hw
            cases hw
      | cons a w₀ =>
        let S' := derivLeft S a
        have hsub' : S' ⊆ pool A := derivLeft_subset_pool A hsub a
        have hinc' : PairwiseIncompat S' := pairwiseIncompat_derivLeft hinc a
        have hstep_iff : ∀ t w₁,
            (∃ x y, t ∈ stepOfSet A S hsub hinc x y ∧ a :: w₀ = x ++ w₁ ++ y) ↔
            (t ∈ targetOfDeriv A S' hsub' hinc' ∧ w₁ = w₀) := by
          intro t w₁
          constructor
          · rintro ⟨x, y, hst, hw⟩
            unfold stepOfSet at hst
            split_ifs at hst
            cases x with
            | nil => exact False.elim hst
            | cons a' x' =>
              cases x' with
              | cons _ _ => exact False.elim hst
              | nil =>
                cases y with
                | cons _ _ => exact False.elim hst
                | nil =>
                  simp only [List.cons_append, List.nil_append, List.append_nil,
                    List.cons.injEq] at hw
                  rcases hw with ⟨rfl, rfl⟩
                  exact ⟨hst, rfl⟩
          · rintro ⟨ht, rfl⟩
            refine ⟨[a], [], ?_, by simp only [List.cons_append, List.nil_append, List.append_nil]⟩
            unfold stepOfSet
            split_ifs
            exact ht
        by_cases hne' : S'.Nonempty
        · by_cases heps' : ∃ p : Q, ([], [], p) ∈ S'
          · have htarg : targetOfDeriv A S' hsub' hinc' = {Sum.inl heps'.choose} := by
              unfold targetOfDeriv
              split_ifs
              rfl
            constructor
            · rintro ⟨x, y, t, w₁, hst, hw, hreach⟩
              obtain ⟨ht, hw1eq⟩ := (hstep_iff t w₁).mp ⟨x, y, hst, hw⟩
              rw [htarg, Set.mem_singleton_iff] at ht
              subst ht hw1eq
              refine ⟨[a], [], heps'.choose, w₁, mem_derivLeft_iff.mp heps'.choose_spec,
                by simp only [List.cons_append, List.nil_append, List.append_nil], hreach⟩
            · rintro ⟨u, v, p, w', hmem, hw, hreach⟩
              have huNe : u ≠ [] := hL (u, v, p) hmem
              cases u with
              | nil => exact False.elim (huNe rfl)
              | cons a' u' =>
                simp only [List.cons_append, List.cons.injEq] at hw
                rcases hw with ⟨rfl, hw0⟩
                have hmem' : (u', v, p) ∈ S' := mem_derivLeft_iff.mpr hmem
                have hEq := eq_of_mem_of_nil_nil_mem hinc' heps'.choose_spec hmem'
                rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
                rcases Prod.mk.inj hEq2 with ⟨rfl, hpEq⟩
                simp only [List.nil_append, List.append_nil] at hw0
                obtain ⟨x, y, hst, hweq⟩ := (hstep_iff (Sum.inl p) w₀).mpr
                  ⟨by rw [htarg, ← hpEq]; exact Set.mem_singleton _, rfl⟩
                exact ⟨x, y, Sum.inl p, w₀, hst, hweq, hw0 ▸ hreach⟩
          · have hnoEps' : ∀ p : Q, ([], [], p) ∉ S' := fun p hp ↦ heps' ⟨p, hp⟩
            let m' : MidState A := ⟨S', hsub', hinc', hne', hnoEps'⟩
            have htarg : targetOfDeriv A S' hsub' hinc' = {Sum.inr m'} := by
              unfold targetOfDeriv
              split_ifs
              rfl
            have hlt : maxComboLen S' ≤ k := by
              have h : maxComboLen S' < maxComboLen S :=
                maxComboLen_derivLeft_lt (S := S) (a := a) hne'
              omega
            have hih := ih S' hsub' hinc' hnoEps' hlt w₀ qF
            have hmStep : (detToOneLimited A hdet).Reaches (Sum.inr m', w₀) (Sum.inl qF, []) ↔
                ∃ (x y : List T) (t : Q ⊕ MidState A) (w₁ : List T),
                  t ∈ stepOfSet A S' hsub' hinc' x y ∧ w₀ = x ++ w₁ ++ y ∧
                  (detToOneLimited A hdet).Reaches (t, w₁) (Sum.inl qF, []) := by
              constructor
              · intro hreach
                rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, hrest⟩
                · cases (Prod.mk.inj hEq).1
                · rcases ((detToOneLimited A hdet).step_iff _ _).mp hstep with ⟨x, y, hst, hw0⟩
                  exact ⟨x, y, c.1, c.2, hst, hw0, hrest⟩
              · rintro ⟨x, y, t, w₁, hst, hw0, hrest⟩
                exact Relation.ReflTransGen.head (SensingWKAutomaton.Step.mk hst hw0) hrest
            constructor
            · rintro ⟨x, y, t, w₁, hst, hw, hreach⟩
              obtain ⟨ht, hw1eq⟩ := (hstep_iff t w₁).mp ⟨x, y, hst, hw⟩
              rw [htarg, Set.mem_singleton_iff] at ht
              subst ht hw1eq
              obtain ⟨u', v, p, w', hmem', hw0, hreach'⟩ := hih.mp (hmStep.mp hreach)
              exact ⟨a :: u', v, p, w', mem_derivLeft_iff.mp hmem',
                by simp only [List.cons_append, hw0], hreach'⟩
            · rintro ⟨u, v, p, w', hmem, hw, hreach⟩
              have huNe : u ≠ [] := hL (u, v, p) hmem
              cases u with
              | nil => exact False.elim (huNe rfl)
              | cons a' u' =>
                simp only [List.cons_append, List.cons.injEq] at hw
                rcases hw with ⟨rfl, hw0⟩
                have hm : (detToOneLimited A hdet).Reaches (Sum.inr m', w₀) (Sum.inl qF, []) :=
                  hmStep.mpr (hih.mpr ⟨u', v, p, w', mem_derivLeft_iff.mpr hmem, hw0, hreach⟩)
                obtain ⟨x, y, hst, hweq⟩ := (hstep_iff (Sum.inr m') w₀).mpr
                  ⟨by rw [htarg]; exact Set.mem_singleton _, rfl⟩
                exact ⟨x, y, Sum.inr m', w₀, hst, hweq, hm⟩
        · have htarg : targetOfDeriv A S' hsub' hinc' = ∅ := by
            unfold targetOfDeriv
            split_ifs
            rfl
          constructor
          · rintro ⟨x, y, t, w₁, hst, hw, _⟩
            obtain ⟨ht, _⟩ := (hstep_iff t w₁).mp ⟨x, y, hst, hw⟩
            rw [htarg] at ht
            exact False.elim ht
          · rintro ⟨u, v, p, w', hmem, hw, _⟩
            have huNe : u ≠ [] := hL (u, v, p) hmem
            cases u with
            | nil => exact False.elim (huNe rfl)
            | cons a' u' =>
              simp only [List.cons_append, List.cons.injEq] at hw
              rcases hw with ⟨rfl, _⟩
              exact False.elim (hne' ⟨(u', v, p), mem_derivLeft_iff.mpr hmem⟩)
    · -- Right-reading mode
      have hR : ∀ t ∈ S, t.2.1 ≠ [] := hdich.resolve_left hL
      induction w using List.reverseRecOn with
      | nil =>
        constructor
        · rintro ⟨x, y, t, w₁, hst, hw, _⟩
          unfold stepOfSet at hst
          split_ifs at hst
          cases x with
          | cons _ _ => exact False.elim hst
          | nil =>
            cases y with
            | nil => exact False.elim hst
            | cons a y' =>
              have hlen := congrArg List.length hw
              simp only [List.length_nil, List.length_append, List.length_cons] at hlen
              omega
        · rintro ⟨u, v, p, w', hmem, hw, _⟩
          have hne : v ≠ [] := hR (u, v, p) hmem
          have hlen := congrArg List.length hw
          have hvpos : 0 < v.length := List.length_pos_iff.mpr hne
          simp only [List.length_nil, List.length_append] at hlen
          omega
      | append_singleton w₀ a _ =>
        let S' := derivRight S a
        have hsub' : S' ⊆ pool A := derivRight_subset_pool A hsub a
        have hinc' : PairwiseIncompat S' := pairwiseIncompat_derivRight hinc a
        have hstep_iff : ∀ t w₁,
            (∃ x y, t ∈ stepOfSet A S hsub hinc x y ∧ w₀ ++ [a] = x ++ w₁ ++ y) ↔
            (t ∈ targetOfDeriv A S' hsub' hinc' ∧ w₁ = w₀) := by
          intro t w₁
          constructor
          · rintro ⟨x, y, hst, hw⟩
            unfold stepOfSet at hst
            split_ifs at hst
            cases x with
            | cons _ _ => exact False.elim hst
            | nil =>
              cases y with
              | nil => exact False.elim hst
              | cons a' y' =>
                cases y' with
                | cons _ _ => exact False.elim hst
                | nil =>
                  simp only [List.nil_append] at hw
                  have h1 : w₀ = w₁ := List.append_inj_left' hw rfl
                  have h2 : a = a' := (List.cons.inj (List.append_inj_right' hw rfl)).1
                  subst h1 h2
                  exact ⟨hst, rfl⟩
          · rintro ⟨ht, rfl⟩
            refine ⟨[], [a], ?_, by simp only [List.nil_append]⟩
            unfold stepOfSet
            split_ifs
            exact ht
        by_cases hne' : S'.Nonempty
        · by_cases heps' : ∃ p : Q, ([], [], p) ∈ S'
          · have htarg : targetOfDeriv A S' hsub' hinc' = {Sum.inl heps'.choose} := by
              unfold targetOfDeriv
              split_ifs
              rfl
            constructor
            · rintro ⟨x, y, t, w₁, hst, hw, hreach⟩
              obtain ⟨ht, hw1eq⟩ := (hstep_iff t w₁).mp ⟨x, y, hst, hw⟩
              rw [htarg, Set.mem_singleton_iff] at ht
              subst ht hw1eq
              refine ⟨[], [a], heps'.choose, w₁, mem_derivRight_iff.mp heps'.choose_spec,
                by simp only [List.nil_append], hreach⟩
            · rintro ⟨u, v, p, w', hmem, hw, hreach⟩
              have hvNe : v ≠ [] := hR (u, v, p) hmem
              obtain ⟨v', a', rfl⟩ := exists_snoc_of_ne_nil hvNe
              have hw' : w₀ ++ [a] = (u ++ w' ++ v') ++ [a'] := by
                simpa only [List.append_assoc] using hw
              have h1 : w₀ = u ++ w' ++ v' := List.append_inj_left' hw' rfl
              have h2 : a = a' := (List.cons.inj (List.append_inj_right' hw' rfl)).1
              subst h2
              have hmem' : (u, v', p) ∈ S' := mem_derivRight_iff.mpr hmem
              have hEq := eq_of_mem_of_nil_nil_mem hinc' heps'.choose_spec hmem'
              rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
              rcases Prod.mk.inj hEq2 with ⟨rfl, hpEq⟩
              simp only [List.nil_append, List.append_nil] at h1
              obtain ⟨x, y, hst, hweq⟩ := (hstep_iff (Sum.inl p) w₀).mpr
                ⟨by rw [htarg, ← hpEq]; exact Set.mem_singleton _, rfl⟩
              exact ⟨x, y, Sum.inl p, w₀, hst, hweq, h1 ▸ hreach⟩
          · have hnoEps' : ∀ p : Q, ([], [], p) ∉ S' := fun p hp ↦ heps' ⟨p, hp⟩
            let m' : MidState A := ⟨S', hsub', hinc', hne', hnoEps'⟩
            have htarg : targetOfDeriv A S' hsub' hinc' = {Sum.inr m'} := by
              unfold targetOfDeriv
              split_ifs
              rfl
            have hlt : maxComboLen S' ≤ k := by
              have h : maxComboLen S' < maxComboLen S :=
                maxComboLen_derivRight_lt (S := S) (a := a) hne'
              omega
            have hih := ih S' hsub' hinc' hnoEps' hlt w₀ qF
            have hmStep : (detToOneLimited A hdet).Reaches (Sum.inr m', w₀) (Sum.inl qF, []) ↔
                ∃ (x y : List T) (t : Q ⊕ MidState A) (w₁ : List T),
                  t ∈ stepOfSet A S' hsub' hinc' x y ∧ w₀ = x ++ w₁ ++ y ∧
                  (detToOneLimited A hdet).Reaches (t, w₁) (Sum.inl qF, []) := by
              constructor
              · intro hreach
                rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, hrest⟩
                · cases (Prod.mk.inj hEq).1
                · rcases ((detToOneLimited A hdet).step_iff _ _).mp hstep with ⟨x, y, hst, hw0⟩
                  exact ⟨x, y, c.1, c.2, hst, hw0, hrest⟩
              · rintro ⟨x, y, t, w₁, hst, hw0, hrest⟩
                exact Relation.ReflTransGen.head (SensingWKAutomaton.Step.mk hst hw0) hrest
            constructor
            · rintro ⟨x, y, t, w₁, hst, hw, hreach⟩
              obtain ⟨ht, hw1eq⟩ := (hstep_iff t w₁).mp ⟨x, y, hst, hw⟩
              rw [htarg, Set.mem_singleton_iff] at ht
              subst ht hw1eq
              obtain ⟨u, v', p, w', hmem', hw0, hreach'⟩ := hih.mp (hmStep.mp hreach)
              exact ⟨u, v' ++ [a], p, w', mem_derivRight_iff.mp hmem',
                by rw [hw0]; simp only [List.append_assoc], hreach'⟩
            · rintro ⟨u, v, p, w', hmem, hw, hreach⟩
              have hvNe : v ≠ [] := hR (u, v, p) hmem
              obtain ⟨v', a', rfl⟩ := exists_snoc_of_ne_nil hvNe
              have hw' : w₀ ++ [a] = (u ++ w' ++ v') ++ [a'] := by
                simpa only [List.append_assoc] using hw
              have h1 : w₀ = u ++ w' ++ v' := List.append_inj_left' hw' rfl
              have h2 : a = a' := (List.cons.inj (List.append_inj_right' hw' rfl)).1
              subst h2
              have hm : (detToOneLimited A hdet).Reaches (Sum.inr m', w₀) (Sum.inl qF, []) :=
                hmStep.mpr (hih.mpr ⟨u, v', p, w', mem_derivRight_iff.mpr hmem, h1, hreach⟩)
              obtain ⟨x, y, hst, hweq⟩ := (hstep_iff (Sum.inr m') w₀).mpr
                ⟨by rw [htarg]; exact Set.mem_singleton _, rfl⟩
              exact ⟨x, y, Sum.inr m', w₀, hst, hweq, hm⟩
        · have htarg : targetOfDeriv A S' hsub' hinc' = ∅ := by
            unfold targetOfDeriv
            split_ifs
            rfl
          constructor
          · rintro ⟨x, y, t, w₁, hst, hw, _⟩
            obtain ⟨ht, _⟩ := (hstep_iff t w₁).mp ⟨x, y, hst, hw⟩
            rw [htarg] at ht
            exact False.elim ht
          · rintro ⟨u, v, p, w', hmem, hw, _⟩
            have hvNe : v ≠ [] := hR (u, v, p) hmem
            obtain ⟨v', a', rfl⟩ := exists_snoc_of_ne_nil hvNe
            have hw' : w₀ ++ [a] = (u ++ w' ++ v') ++ [a'] := by
              simpa only [List.append_assoc] using hw
            have h2 : a = a' := (List.cons.inj (List.append_inj_right' hw' rfl)).1
            subst h2
            exact False.elim (hne' ⟨(u, v', p), mem_derivRight_iff.mpr hmem⟩)

private lemma detToOneLimited_accepts_nil_iff [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic) (q : Q) :
    (∃ sF ∈ (detToOneLimited A hdet).accept,
      (detToOneLimited A hdet).Reaches (Sum.inl q, []) (sF, [])) ↔
    (∃ qF ∈ A.accept, A.Reaches (q, []) (qF, [])) := by
  constructor
  · rintro ⟨sF, hsF, hreach⟩
    rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨_, hstep, _⟩
    · have hs : Sum.inl q = sF := (Prod.mk.inj hEq).1
      subst hs
      rcases hsF with ⟨q', hEq', heff⟩
      have hq : q = q' := Sum.inl.inj hEq'
      subst hq
      exact heff
    · exfalso
      rcases ((detToOneLimited A hdet).step_iff _ _).mp hstep with ⟨x, y, hst, hw0⟩
      have h1 := (detToOneLimited A hdet).isOneLimited_iff.mp
        (detToOneLimited_isOneLimited A hdet) _ _ x y hst
      have hlen0 := congrArg List.length hw0
      simp only [List.length_nil, List.length_append] at hlen0
      rcases h1 with ⟨hx, _⟩ | ⟨_, hy⟩ <;> omega
  · intro hacc
    exact ⟨Sum.inl q, ⟨q, rfl, hacc⟩, Relation.ReflTransGen.refl⟩

private lemma detToOneLimited_accepts_iff [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic) :
    ∀ (n : ℕ) (w : List T), w.length ≤ n → ∀ q : Q,
      (∃ sF ∈ (detToOneLimited A hdet).accept,
        (detToOneLimited A hdet).Reaches (Sum.inl q, w) (sF, [])) ↔
      (∃ qF ∈ A.accept, A.Reaches (q, w) (qF, [])) := by
  intro n
  induction n with
  | zero =>
    intro w hlen q
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hw
    exact detToOneLimited_accepts_nil_iff A hdet q
  | succ n ih =>
    intro w hlen q
    cases w with
    | nil => exact detToOneLimited_accepts_nil_iff A hdet q
    | cons a rest =>
      have hwNe : a :: rest ≠ [] := List.cons_ne_nil a rest
      cases hres : resolve A q with
      | none =>
        constructor
        · rintro ⟨sF, _, hreach⟩
          rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨_, hstep, _⟩
          · exact False.elim (hwNe (Prod.mk.inj hEq).2)
          · rcases ((detToOneLimited A hdet).step_iff _ _).mp hstep with ⟨x, y, hst, _⟩
            dsimp only [detToOneLimited, detToOneLimitedStep] at hst
            rw [hres] at hst
            exact False.elim hst
        · rintro ⟨qF, _, hreach⟩
          exact False.elim (not_reaches_of_resolve_eq_none A hdet hwNe hres hreach)
      | some q' =>
        obtain ⟨m, _, hmIter, hq'Eps⟩ := resolve_eq_some_spec A hres
        have hnoEps : ∀ p : Q, ([], [], p) ∉ transOf A q' := by
          intro p hp
          rw [mem_transOf_iff] at hp
          exact (epsNext_eq_none_iff A).mp hq'Eps p hp
        constructor
        · rintro ⟨sF, ⟨qF, rfl, heff⟩, hreach⟩
          rcases Relation.ReflTransGen.cases_head hreach with hEq | ⟨c, hstep, hrest⟩
          · exact False.elim (hwNe (Prod.mk.inj hEq).2)
          · rcases ((detToOneLimited A hdet).step_iff _ _).mp hstep with ⟨x, y, hst, hw⟩
            dsimp only [detToOneLimited, detToOneLimitedStep] at hst
            rw [hres] at hst
            have hsim := (stepOfSet_sim A hdet (maxComboLen (transOf A q'))
              (transOf A q') (transOf_subset_pool A q') (pairwiseIncompat_transOf A hdet q')
              hnoEps le_rfl (a :: rest) qF).mp ⟨x, y, c.1, c.2, hst, hw, hrest⟩
            obtain ⟨u, v, p, w', hmem, hw', hreach'⟩ := hsim
            have hstepA : p ∈ A.step q' u v := (mem_transOf_iff A q').mp hmem
            have huv : u ≠ [] ∨ v ≠ [] := by
              by_contra hboth
              push Not at hboth
              rcases hboth with ⟨rfl, rfl⟩
              exact hnoEps p hmem
            have hw'len : w'.length ≤ n := by
              have hle' := congrArg List.length hw'
              simp only [List.length_cons, List.length_append] at hle'
              simp only [List.length_cons] at hlen
              have hpos : 0 < u.length + v.length := by
                rcases huv with hu | hv
                · have := List.length_pos_iff.mpr hu; omega
                · have := List.length_pos_iff.mpr hv; omega
              omega
            obtain ⟨qF', hqF', hreachA⟩ :=
              (ih w' hw'len p).mp ⟨Sum.inl qF, ⟨qF, rfl, heff⟩, hreach'⟩
            refine ⟨qF', hqF', (reaches_of_epsIter_eq_some A hdet hmIter (a :: rest)).trans ?_⟩
            exact Relation.ReflTransGen.head (SensingWKAutomaton.Step.mk hstepA hw') hreachA
        · rintro ⟨qF, hqF, hreach⟩
          have hreach' : A.Reaches (q', a :: rest) (qF, []) :=
            reaches_of_epsIter_eq_some_rev A hdet hwNe hmIter hreach
          rcases Relation.ReflTransGen.cases_head hreach' with hEq | ⟨c, hstep, hrest⟩
          · exact False.elim (hwNe (Prod.mk.inj hEq).2)
          · rcases (A.step_iff _ _).mp hstep with ⟨u, v, hstepA, hw'⟩
            rcases c with ⟨p, w'⟩
            have hmem : (u, v, p) ∈ transOf A q' := (mem_transOf_iff A q').mpr hstepA
            have huv : u ≠ [] ∨ v ≠ [] := by
              by_contra hboth
              push Not at hboth
              rcases hboth with ⟨rfl, rfl⟩
              exact hnoEps p hmem
            have hw'len : w'.length ≤ n := by
              have hle' := congrArg List.length hw'
              simp only [List.length_cons, List.length_append] at hle'
              simp only [List.length_cons] at hlen
              have hpos : 0 < u.length + v.length := by
                rcases huv with hu | hv
                · have := List.length_pos_iff.mpr hu; omega
                · have := List.length_pos_iff.mpr hv; omega
              omega
            obtain ⟨sF, ⟨qF', rfl, heff⟩, hreachB⟩ := (ih w' hw'len p).mpr ⟨qF, hqF, hrest⟩
            have hsim := (stepOfSet_sim A hdet (maxComboLen (transOf A q'))
              (transOf A q') (transOf_subset_pool A q') (pairwiseIncompat_transOf A hdet q')
              hnoEps le_rfl (a :: rest) qF').mpr ⟨u, v, p, w', hmem, hw', hreachB⟩
            obtain ⟨x, y, t, w₁, hst, hw, hrestB⟩ := hsim
            refine ⟨Sum.inl qF', ⟨qF', rfl, heff⟩, ?_⟩
            refine Relation.ReflTransGen.head (SensingWKAutomaton.Step.mk ?_ hw) hrestB
            dsimp only [detToOneLimited, detToOneLimitedStep]
            rw [hres]
            exact hst

private lemma detToOneLimited_language [Fintype Q] [DecidableEq T] [DecidableEq Q]
    (A : SensingWKAutomaton T Q) (hdet : A.IsDeterministic) :
    (detToOneLimited A hdet).language = A.language := by
  ext w
  rw [SensingWKAutomaton.mem_language_iff, SensingWKAutomaton.mem_language_iff]
  exact detToOneLimited_accepts_iff A hdet w.length w le_rfl A.start

end DetToD1

/-- **Normal-form theorem of Nagy & Parchami (`Acta Informatica` 58, 2021; cited in
Section 4.3, `main.tex:648`)**: the class `2detLIN` of languages accepted by deterministic sensing
$5' \to 3'$ WK automata equals the class `D1` of languages accepted by deterministic 1-limited
sensing $5' \to 3'$ WK automata. -/
theorem twoDetLIN_eq_d1Lang (T : Type u) : twoDetLIN T = d1Lang T := by
  ext L
  rw [mem_twoDetLIN_iff, mem_d1Lang_iff]
  constructor
  · rintro ⟨Q, hfin, A, hdet, rfl⟩
    classical
    let B := detToOneLimited A hdet
    obtain ⟨Q₀, hfin₀, e, hlang⟩ := exists_type0_reindex B
    refine ⟨Q₀, hfin₀, B.reindex e, (B.reindex e).isD1_iff.mpr
      ⟨B.isDeterministic_reindex e (detToOneLimited_isDeterministic A hdet),
       B.isOneLimited_reindex e (detToOneLimited_isOneLimited A hdet)⟩, ?_⟩
    rw [hlang, detToOneLimited_language A hdet]
  · rintro ⟨Q, hfin, A, hD1, rfl⟩
    exact ⟨Q, hfin, A, (A.isD1_iff.mp hD1).1, rfl⟩

/-- **Section 4.3, Theorem 3** (`main.tex:643-651`):
the class of languages accepted by `qD1` sensing $5' \to 3'$ WK automata includes `2detLIN`. -/
theorem twoDetLIN_subset_qD1Lang (T : Type u) : twoDetLIN T ⊆ qD1Lang T := by
  rw [twoDetLIN_eq_d1Lang]
  exact d1Lang_subset_qD1Lang T

end Papers.arxiv_2208_14730
